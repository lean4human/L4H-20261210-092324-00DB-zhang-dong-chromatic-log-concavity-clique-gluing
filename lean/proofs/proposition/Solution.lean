import Target

private lemma isChromaticPolynomial_unique {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q : Polynomial ℝ}
    (hp : ZhangDongP6.IsChromaticPolynomial G p)
    (hq : ZhangDongP6.IsChromaticPolynomial G q) : p = q := by
  have hsub : p - q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub_set : Set.range (fun k : ℕ => (k.succ : ℝ)) ⊆ {x | (p - q).IsRoot x} := by
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub]
      rw [hp k, hq k, sub_self]
    exact (Set.infinite_range_of_injective (fun a b h => by
      exact Nat.succ.inj (Nat.cast_injective h))).mono hsub_set
  exact sub_eq_zero.mp hsub

private noncomputable def fallingPoly (s : ℕ) : Polynomial ℝ :=
  Finset.prod (Finset.range s) (fun r => Polynomial.X - Polynomial.C (r : ℝ))

private lemma fallingPoly_one : fallingPoly 1 = Polynomial.X := by
  unfold fallingPoly
  simp

private lemma fallingPoly_two : fallingPoly 2 = Polynomial.X * (Polynomial.X - 1) := by
  unfold fallingPoly
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  simp

private lemma fallingPoly_eval_nat (s m : ℕ) :
    (fallingPoly s).eval (m : ℝ) = (m.descFactorial s : ℝ) := by
  unfold fallingPoly
  rw [Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  by_cases hms : s ≤ m
  · apply Finset.prod_congr rfl
    intro r hr
    have hrm : r ≤ m := le_trans (le_of_lt (Finset.mem_range.mp hr)) hms
    simp [Nat.cast_sub hrm]
  · have hlt : m < s := not_le.mp hms
    have hmem : m ∈ Finset.range s := Finset.mem_range.mpr hlt
    have h1 : Finset.prod (Finset.range s)
        (fun r => (Polynomial.X - Polynomial.C (r : ℝ)).eval (m : ℝ)) = 0 := by
      apply Finset.prod_eq_zero hmem
      simp
    have h2 : Finset.prod (Finset.range s) (fun r => ((m - r : ℕ) : ℝ)) = 0 := by
      apply Finset.prod_eq_zero hmem
      simp
    rw [h1, h2]

private lemma chromPoly_bot_one :
    ZhangDongP6.IsChromaticPolynomial (⊥ : SimpleGraph (Fin 1)) Polynomial.X := by
  intro k
  simp only [Polynomial.eval_X]
  have e : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin k.succ) ≃ Fin k.succ :=
    { toFun := fun c => c 0
      invFun := fun a => SimpleGraph.Coloring.mk (fun _ => a) (by intro u v h; exact False.elim h)
      left_inv := fun c => DFunLike.ext _ _ (fun x => by fin_cases x; rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma chromPoly_top (b : ℕ) :
    ZhangDongP6.IsChromaticPolynomial (⊤ : SimpleGraph (Fin b)) (fallingPoly b) := by
  intro k
  rw [fallingPoly_eval_nat]
  have e : (⊤ : SimpleGraph (Fin b)).Coloring (Fin k.succ) ≃ (Fin b ↪ Fin k.succ) :=
    { toFun := fun c => ⟨fun x => c x, by
        intro x y hxy
        by_contra hne
        exact c.valid hne hxy⟩
      invFun := fun f => SimpleGraph.Coloring.mk f (by
        intro x y hne hfeq
        exact hne (f.injective hfeq))
      left_inv := fun c => DFunLike.ext _ _ (fun _ => rfl)
      right_inv := fun f => by ext x; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]

private lemma cycle_coloring_count_aux (k : ℕ) :
    ∀ r : ℕ,
      (Nat.card {f : Fin (r + 1) → Fin k.succ //
          (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last r)} : ℝ) =
        ((k : ℝ) ^ r + (k : ℝ) * (-1 : ℝ) ^ r) ∧
      (Nat.card {f : Fin (r + 1) → Fin k.succ //
          (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last r)} : ℝ) =
        ((k : ℝ) ^ (r + 1) - (k : ℝ) * (-1 : ℝ) ^ r) := by
  intro r
  induction r with
  | zero =>
    constructor
    · have e : {f : Fin 1 → Fin k.succ //
          (∀ i : Fin 0, f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last 0)} ≃ Fin k.succ :=
        { toFun := fun f => f.val 0
          invFun := fun a => ⟨fun _ => a, fun i => Fin.elim0 i, rfl⟩
          left_inv := fun f => by ext x; fin_cases x; rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      push_cast
      ring
    · have : IsEmpty {f : Fin 1 → Fin k.succ //
          (∀ i : Fin 0, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last 0)} :=
        ⟨fun f => f.prop.2 rfl⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      push_cast
      ring
  | succ r ih =>
    have htotal :
        (Nat.card {f : Fin (r + 2) → Fin k.succ //
            ∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ} : ℝ) =
          (k : ℝ) * (Nat.card {f : Fin (r + 1) → Fin k.succ //
            ∀ i : Fin r, f i.castSucc ≠ f i.succ} : ℝ) := by
      let A := {f : Fin (r + 2) → Fin k.succ // ∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ}
      let B := Σ (g : {f : Fin (r + 1) → Fin k.succ // ∀ i : Fin r, f i.castSucc ≠ f i.succ}),
        {c : Fin k.succ // c ≠ g.val (Fin.last r)}
      let toB : A → B := fun f =>
        ⟨⟨fun i => f.val i.castSucc, fun i => f.prop i.castSucc⟩,
         ⟨f.val (Fin.last (r + 1)), Ne.symm (f.prop (Fin.last r))⟩⟩
      have hbij : Function.Bijective toB := by
        constructor
        · intro f₁ f₂ h
          apply Subtype.ext
          funext x
          refine Fin.lastCases ?_ ?_ x
          · have h2 := congrArg (fun p : B => p.2.val) h
            exact h2
          · intro j
            have h1 := congrArg (fun p : B => p.1.val j) h
            exact h1
        · rintro ⟨⟨g, hg⟩, ⟨c, hc⟩⟩
          let f : Fin (r + 2) → Fin k.succ := Fin.snoc (α := fun _ => Fin k.succ) g c
          have hf : ∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · change f (Fin.last r).castSucc ≠ f (Fin.last (r + 1))
              simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
              exact Ne.symm hc
            · intro j
              have hs : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hs]
              simp only [f, Fin.snoc_castSucc]
              exact hg j
          refine ⟨⟨f, hf⟩, ?_⟩
          have h1 : (⟨fun i => f i.castSucc, fun i => hf i.castSucc⟩ :
              {f : Fin (r + 1) → Fin k.succ // ∀ i : Fin r, f i.castSucc ≠ f i.succ}) = ⟨g, hg⟩ := by
            apply Subtype.ext; funext i; simp [f]
          have h2 : f (Fin.last (r + 1)) = c := by simp [f]
          refine Sigma.ext h1 ?_
          have hlast : (fun i : Fin (r + 1) => f i.castSucc) (Fin.last r) = g (Fin.last r) :=
            congrArg (fun p => p.val (Fin.last r)) h1
          exact (Subtype.heq_iff_coe_eq (fun x => by change (x ≠ (fun i : Fin (r + 1) => f i.castSucc) (Fin.last r)) ↔ _; rw [hlast])).mpr h2
      rw [Nat.card_congr (Equiv.ofBijective toB hbij), Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib : ∀ g : {f : Fin (r + 1) → Fin k.succ // ∀ i : Fin r, f i.castSucc ≠ f i.succ},
          Fintype.card {c : Fin k.succ // c ≠ g.val (Fin.last r)} = k := by
        intro g
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have hu : Fintype.card {c : Fin k.succ // c = g.val (Fin.last r)} = 1 :=
          Fintype.card_unique
        rw [hu]
        omega
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul,
                 Nat.card_eq_fintype_card]
      ring
    have hsplit_r :
        (Nat.card {f : Fin (r + 1) → Fin k.succ //
            ∀ i : Fin r, f i.castSucc ≠ f i.succ} : ℝ) =
          (Nat.card {f : Fin (r + 1) → Fin k.succ //
            (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last r)} : ℝ) +
          (Nat.card {f : Fin (r + 1) → Fin k.succ //
            (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last r)} : ℝ) := by
      have e : {f : Fin (r + 1) → Fin k.succ // ∀ i : Fin r, f i.castSucc ≠ f i.succ} ≃
          {f : Fin (r + 1) → Fin k.succ //
            (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last r)} ⊕
          {f : Fin (r + 1) → Fin k.succ //
            (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last r)} :=
        { toFun := fun f =>
            if h : f.val 0 = f.val (Fin.last r) then
              Sum.inl ⟨f.val, f.prop, h⟩
            else
              Sum.inr ⟨f.val, f.prop, h⟩
          invFun := fun s => s.elim (fun a => ⟨a.val, a.prop.1⟩) (fun b => ⟨b.val, b.prop.1⟩)
          left_inv := fun f => by by_cases h : f.val 0 = f.val (Fin.last r) <;> simp [h]
          right_inv := fun s => by
            cases s with
            | inl a => simp [a.prop.2]
            | inr b => simp [b.prop.2] }
      rw [Nat.card_congr e, Nat.card_sum, Nat.cast_add]
    have hsplit_s :
        (Nat.card {f : Fin (r + 2) → Fin k.succ //
            ∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ} : ℝ) =
          (Nat.card {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last (r + 1))} : ℝ) +
          (Nat.card {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last (r + 1))} : ℝ) := by
      have e : {f : Fin (r + 2) → Fin k.succ // ∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ} ≃
          {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last (r + 1))} ⊕
          {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last (r + 1))} :=
        { toFun := fun f =>
            if h : f.val 0 = f.val (Fin.last (r + 1)) then
              Sum.inl ⟨f.val, f.prop, h⟩
            else
              Sum.inr ⟨f.val, f.prop, h⟩
          invFun := fun s => s.elim (fun a => ⟨a.val, a.prop.1⟩) (fun b => ⟨b.val, b.prop.1⟩)
          left_inv := fun f => by by_cases h : f.val 0 = f.val (Fin.last (r + 1)) <;> simp [h]
          right_inv := fun s => by
            cases s with
            | inl a => simp [a.prop.2]
            | inr b => simp [b.prop.2] }
      rw [Nat.card_congr e, Nat.card_sum, Nat.cast_add]
    have hsame :
        Nat.card {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last (r + 1))} =
        Nat.card {f : Fin (r + 1) → Fin k.succ //
            (∀ i : Fin r, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last r)} := by
      apply Nat.card_congr
      exact
        { toFun := fun f =>
            ⟨fun i => f.val i.castSucc,
             fun i => f.prop.1 i.castSucc,
             by
               have h1 := f.prop.1 (Fin.last r)
               have h2 := f.prop.2
               change f.val 0 ≠ f.val (Fin.last r).castSucc
               rw [h2]
               exact Ne.symm h1⟩
          invFun := fun g =>
            ⟨Fin.snoc (α := fun _ => Fin k.succ) g.val (g.val 0),
             by
               intro i
               refine Fin.lastCases ?_ ?_ i
               · simp [Fin.snoc_castSucc, Fin.snoc_last, Ne.symm g.prop.2]
               · intro j
                 have hs : j.castSucc.succ = j.succ.castSucc := rfl
                 rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
                 exact g.prop.1 j,
             by
               have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := by ext; rfl
               rw [h0, Fin.snoc_castSucc, Fin.snoc_last]⟩
          left_inv := fun f => by
            apply Subtype.ext
            funext x
            refine Fin.lastCases ?_ ?_ x
            · change Fin.snoc (α := fun _ => Fin k.succ) (fun i => f.val i.castSucc)
                (f.val (0 : Fin (r + 1)).castSucc) (Fin.last (r + 1)) = f.val (Fin.last (r + 1))
              rw [Fin.snoc_last]
              have h0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := by ext; rfl
              rw [h0]
              exact f.prop.2
            · intro j
              simp [Fin.snoc_castSucc]
          right_inv := fun g => by
            apply Subtype.ext
            funext x
            simp [Fin.snoc_castSucc] }
    have hsame_r :
        (Nat.card {f : Fin (r + 2) → Fin k.succ //
            (∀ i : Fin (r + 1), f i.castSucc ≠ f i.succ) ∧ f 0 = f (Fin.last (r + 1))} : ℝ) =
        ((k : ℝ) ^ (r + 1) + (k : ℝ) * (-1 : ℝ) ^ (r + 1)) := by
      rw [hsame, ih.2]
      ring
    refine ⟨hsame_r, ?_⟩
    rw [hsplit_s, hsame_r] at htotal
    rw [hsplit_r, ih.1, ih.2] at htotal
    linarith [htotal, show (k : ℝ) * ((k : ℝ) ^ r + (k : ℝ) * (-1 : ℝ) ^ r +
        ((k : ℝ) ^ (r + 1) - (k : ℝ) * (-1 : ℝ) ^ r)) =
        (k : ℝ) ^ (r + 1) + (k : ℝ) ^ (r + 2) by ring,
      show (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) by ring]

private lemma chromPoly_oddCycle {m : ℕ} {G : SimpleGraph (Fin m)}
    (hC : ZhangDongP6.IsOddCycle G) :
    ZhangDongP6.IsChromaticPolynomial G ((Polynomial.X - 1) ^ m - (Polynomial.X - 1)) := by
  obtain ⟨hm5, hmOdd, e, he⟩ := hC
  intro k
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hm1 : m = (m - 1) + 1 := by omega
  have hr_even : Even (m - 1) := by
    obtain ⟨t, ht⟩ := hmOdd
    exact ⟨t, by omega⟩
  have hcard :
      Nat.card (G.Coloring (Fin k.succ)) =
      Nat.card {f : Fin ((m - 1) + 1) → Fin k.succ //
        (∀ i : Fin (m - 1), f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last (m - 1))} := by
    apply Nat.card_congr
    let e' : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm1.symm
    exact
      { toFun := fun c =>
          ⟨fun i => c (e.symm (e' i)),
           by
             intro i
             apply c.valid
             rw [he]
             left
             simp only [Equiv.apply_symm_apply]
             have h1 : (e' i.castSucc).val + 1 = (e' i.succ).val := rfl
             rw [h1, Nat.mod_eq_of_lt (e' i.succ).isLt],
           by
             apply c.valid
             rw [he]
             right
             simp only [Equiv.apply_symm_apply]
             have hlast : (e' (Fin.last (m - 1))).val = m - 1 := rfl
             have hzero : (e' 0).val = 0 := rfl
             rw [hlast, hzero]
             have : m - 1 + 1 = m := by omega
             rw [this, Nat.mod_self]⟩
        invFun := fun f =>
          SimpleGraph.Coloring.mk (fun v => f.val (e'.symm (e v))) (by
            intro u v huv
            rw [he] at huv
            have hstep : ∀ a b : Fin m, (a.val + 1) % m = b.val →
                f.val (e'.symm a) ≠ f.val (e'.symm b) := by
              intro a b hab
              by_cases ha : a.val + 1 < m
              · rw [Nat.mod_eq_of_lt ha] at hab
                let idx : Fin (m - 1) := ⟨a.val, by omega⟩
                have h1 : e'.symm a = idx.castSucc := by ext; rfl
                have h2 : e'.symm b = idx.succ := by ext; exact hab.symm
                rw [h1, h2]
                exact f.prop.1 idx
              · have ha' : a.val = m - 1 := by omega
                have hb' : b.val = 0 := by
                  rw [ha', show m - 1 + 1 = m by omega, Nat.mod_self] at hab
                  exact hab.symm
                have h1 : e'.symm a = Fin.last (m - 1) := by ext; exact ha'
                have h2 : e'.symm b = 0 := by ext; exact hb'
                rw [h1, h2]
                exact Ne.symm f.prop.2
            rcases huv with h1 | h2
            · exact hstep (e u) (e v) h1
            · exact Ne.symm (hstep (e v) (e u) h2))
        left_inv := fun c => DFunLike.ext _ _ (fun v => by
          change c (e.symm (e' (e'.symm (e v)))) = c v; simp)
        right_inv := fun f => Subtype.ext (funext fun i => by
          change f.val (e'.symm (e (e.symm (e' i)))) = f.val i; simp) }
  rw [hcard]
  have haux := (cycle_coloring_count_aux k (m - 1)).2
  rw [hr_even.neg_one_pow, mul_one] at haux
  rw [haux]
  have hsub : ((k.succ : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  rw [hsub, ← hm1]

private lemma perm_extend_embedding {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f g : α ↪ β) :
    ∃ π : Equiv.Perm β, ∀ a, π (f a) = g a := by
  have hcard : Fintype.card {b : β // b ∉ Set.range f} =
      Fintype.card {b : β // b ∉ Set.range g} := by
    have hf : Fintype.card {b : β // b ∈ Set.range f} = Fintype.card α :=
      Fintype.card_congr (Equiv.ofInjective f f.injective).symm
    have hg : Fintype.card {b : β // b ∈ Set.range g} = Fintype.card α :=
      Fintype.card_congr (Equiv.ofInjective g g.injective).symm
    have h1 := Fintype.card_subtype_compl (fun b : β => b ∈ Set.range f)
    have h2 := Fintype.card_subtype_compl (fun b : β => b ∈ Set.range g)
    omega
  obtain ⟨e_comp⟩ := Fintype.truncEquivOfCardEq hcard
  let e_range : {b : β // b ∈ Set.range f} ≃ {b : β // b ∈ Set.range g} :=
    (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
  let π : Equiv.Perm β :=
    (Equiv.sumCompl (fun b : β => b ∈ Set.range f)).symm.trans
      ((Equiv.sumCongr e_range e_comp).trans
        (Equiv.sumCompl (fun b : β => b ∈ Set.range g)))
  refine ⟨π, fun a => ?_⟩
  have hmem : f a ∈ Set.range f := ⟨a, rfl⟩
  change ((Equiv.sumCompl (fun b : β => b ∈ Set.range g))
    ((Equiv.sumCongr e_range e_comp)
      ((Equiv.sumCompl (fun b : β => b ∈ Set.range f)).symm (f a)))) = g a
  have hsymm : (Equiv.sumCompl (fun b : β => b ∈ Set.range f)).symm (f a) =
      Sum.inl ⟨f a, hmem⟩ := by
    apply (Equiv.sumCompl (fun b : β => b ∈ Set.range f)).injective
    simp
  rw [hsymm]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (e_range ⟨f a, hmem⟩).val = g a
  simp [e_range]

private lemma card_coloring_glue {h b n s : ℕ}
    {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
    (hGlue : ZhangDongP6.Glue H B s G) (m : ℕ) :
    Nat.card (G.Coloring (Fin m)) * m.descFactorial s =
      Nat.card (H.Coloring (Fin m)) * Nat.card (B.Coloring (Fin m)) ∧
    (m < s → Nat.card (G.Coloring (Fin m)) = 0 ∧ Nat.card (H.Coloring (Fin m)) = 0) := by
  obtain ⟨i, j, hcov, hcard_s, hclH, hclB, hadj⟩ := hGlue
  let SH := {a : Fin h // i a ∈ Set.range j}
  let SB := {x : Fin b // j x ∈ Set.range i}
  have hcardSH : Fintype.card SH = s := by
    rw [← hcard_s, Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact
      { toFun := fun a => ⟨i a.val, Set.mem_range_self a.val, a.prop⟩
        invFun := fun v =>
          ⟨Classical.choose v.prop.1, by
            rw [Classical.choose_spec v.prop.1]
            exact v.prop.2⟩
        left_inv := fun a =>
          Subtype.ext (i.injective (Classical.choose_spec (Set.mem_range_self a.val)))
        right_inv := fun v =>
          Subtype.ext (Classical.choose_spec v.prop.1) }
  let eSB : SH ≃ SB :=
    { toFun := fun a => ⟨Classical.choose a.prop, by
        rw [Classical.choose_spec a.prop]
        exact Set.mem_range_self a.val⟩
      invFun := fun x => ⟨Classical.choose x.prop, by
        rw [Classical.choose_spec x.prop]
        exact Set.mem_range_self x.val⟩
      left_inv := fun a => by
        apply Subtype.ext
        apply i.injective
        have h1 : j (Classical.choose a.prop) ∈ Set.range i := by
          rw [Classical.choose_spec a.prop]; exact Set.mem_range_self a.val
        rw [Classical.choose_spec h1, Classical.choose_spec a.prop]
      right_inv := fun x => by
        apply Subtype.ext
        apply j.injective
        have h1 : i (Classical.choose x.prop) ∈ Set.range j := by
          rw [Classical.choose_spec x.prop]; exact Set.mem_range_self x.val
        rw [Classical.choose_spec h1, Classical.choose_spec x.prop] }
  have heSB_eq : ∀ a : SH, i a.val = j (eSB a).val := fun a =>
    (Classical.choose_spec a.prop).symm
  let Pairs := {p : H.Coloring (Fin m) × B.Coloring (Fin m) //
    ∀ a : SH, p.1 a.val = p.2 (eSB a).val}
  let colorOfPair (p : Pairs) (v : Fin n) : Fin m :=
    if hv : v ∈ Set.range i then p.val.1 (Classical.choose hv)
    else p.val.2 (Classical.choose (by
      have hmem : v ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
      exact hmem.resolve_left hv))
  have hcp_i : ∀ (p : Pairs) (a : Fin h), colorOfPair p (i a) = p.val.1 a := by
    intro p a
    dsimp only [colorOfPair]
    rw [dite_eq_left (Set.mem_range_self a)]
    congr 1
    exact i.injective (Classical.choose_spec (Set.mem_range_self a))
  have hcp_j : ∀ (p : Pairs) (x : Fin b), colorOfPair p (j x) = p.val.2 x := by
    intro p x
    dsimp only [colorOfPair]
    by_cases hmem : j x ∈ Set.range i
    · rw [dite_eq_left hmem]
      let a : SH := ⟨Classical.choose hmem, by
        rw [Classical.choose_spec hmem]; exact Set.mem_range_self x⟩
      rw [p.prop a]
      congr 1
      apply j.injective
      rw [← heSB_eq a, Classical.choose_spec hmem]
    · rw [dite_eq_right hmem]
      congr 1
      exact j.injective (Classical.choose_spec (by
        have hm : j x ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
        exact hm.resolve_left hmem))
  have eG : G.Coloring (Fin m) ≃ Pairs :=
    { toFun := fun c =>
        ⟨(SimpleGraph.Coloring.mk (fun a => c (i a)) (fun huv => c.valid ((hadj _ _).mpr (Or.inl ⟨_, _, rfl, rfl, huv⟩))),
          SimpleGraph.Coloring.mk (fun x => c (j x)) (fun huv => c.valid ((hadj _ _).mpr (Or.inr ⟨_, _, rfl, rfl, huv⟩)))),
         fun a => by change c (i a.val) = c (j (eSB a).val); rw [heSB_eq a]⟩
      invFun := fun p =>
        SimpleGraph.Coloring.mk (colorOfPair p) (by
          intro u v huv
          rw [hadj] at huv
          rcases huv with ⟨a, a', rfl, rfl, haa'⟩ | ⟨x, x', rfl, rfl, hxx'⟩
          · rw [hcp_i, hcp_i]; exact p.val.1.valid haa'
          · rw [hcp_j, hcp_j]; exact p.val.2.valid hxx')
      left_inv := fun c => DFunLike.ext _ _ (fun v => by
        have hmem : v ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
        rcases hmem with ⟨a, rfl⟩ | ⟨x, rfl⟩
        · exact hcp_i _ a
        · exact hcp_j _ x)
      right_inv := fun p => Subtype.ext (Prod.ext
        (DFunLike.ext _ _ (fun a => hcp_i p a))
        (DFunLike.ext _ _ (fun x => hcp_j p x))) }
  rw [Nat.card_congr eG]
  let resH : H.Coloring (Fin m) → (SH ↪ Fin m) := fun cH =>
    ⟨fun a => cH a.val, by
      intro a₁ a₂ h
      by_contra hne
      have hne' : a₁.val ≠ a₂.val := fun heq => hne (Subtype.ext heq)
      exact cH.valid (hclH a₁.prop a₂.prop hne') h⟩
  let resB : B.Coloring (Fin m) → (SH ↪ Fin m) := fun cB =>
    ⟨fun a => cB (eSB a).val, by
      intro a₁ a₂ h
      by_contra hne
      have hne' : (eSB a₁).val ≠ (eSB a₂).val := fun heq =>
        hne (eSB.injective (Subtype.ext heq))
      exact cB.valid (hclB (eSB a₁).prop (eSB a₂).prop hne') h⟩
  have hfib_eq : ∀ φ₁ φ₂ : SH ↪ Fin m,
      Fintype.card {cB : B.Coloring (Fin m) // resB cB = φ₁} =
      Fintype.card {cB : B.Coloring (Fin m) // resB cB = φ₂} := by
    intro φ₁ φ₂
    obtain ⟨π, hπ⟩ := perm_extend_embedding φ₁ φ₂
    apply Fintype.card_congr
    exact
      { toFun := fun c =>
          ⟨SimpleGraph.Coloring.mk (fun x => π (c.val x)) (fun huv h => c.val.valid huv (π.injective h)),
           by
             apply Function.Embedding.ext
             intro a
             change π (c.val (eSB a).val) = φ₂ a
             have hc : c.val (eSB a).val = φ₁ a := congrFun (congrArg DFunLike.coe c.prop) a
             rw [hc, hπ a]⟩
        invFun := fun c =>
          ⟨SimpleGraph.Coloring.mk (fun x => π.symm (c.val x)) (fun huv h => c.val.valid huv (π.symm.injective h)),
           by
             apply Function.Embedding.ext
             intro a
             change π.symm (c.val (eSB a).val) = φ₁ a
             have hc : c.val (eSB a).val = φ₂ a := congrFun (congrArg DFunLike.coe c.prop) a
             rw [hc, ← hπ a, Equiv.symm_apply_apply]⟩
        left_inv := fun c => Subtype.ext (DFunLike.ext _ _ (fun x => by
          change π.symm (π (c.val x)) = c.val x; exact Equiv.symm_apply_apply π _))
        right_inv := fun c => Subtype.ext (DFunLike.ext _ _ (fun x => by
          change π (π.symm (c.val x)) = c.val x; exact Equiv.apply_symm_apply π _)) }
  constructor
  · by_cases hEmb : Nonempty (SH ↪ Fin m)
    · obtain ⟨φ₀⟩ := hEmb
      let d := Fintype.card {cB : B.Coloring (Fin m) // resB cB = φ₀}
      have hBcard : Fintype.card (B.Coloring (Fin m)) = m.descFactorial s * d := by
        have h1 : Fintype.card (B.Coloring (Fin m)) =
            ∑ φ : SH ↪ Fin m, Fintype.card {cB : B.Coloring (Fin m) // resB cB = φ} := by
          rw [← Fintype.card_sigma]
          apply Fintype.card_congr
          exact
            { toFun := fun cB => ⟨resB cB, cB, rfl⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨φ, cB, h⟩ => by subst h; rfl }
        rw [h1]
        have h2 : ∀ φ : SH ↪ Fin m,
            Fintype.card {cB : B.Coloring (Fin m) // resB cB = φ} = d := fun φ => hfib_eq φ φ₀
        simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                   Fintype.card_embedding_eq, Fintype.card_fin, hcardSH]
      have hPcard : Fintype.card Pairs = Fintype.card (H.Coloring (Fin m)) * d := by
        have eP : Pairs ≃ Σ cH : H.Coloring (Fin m),
            {cB : B.Coloring (Fin m) // resB cB = resH cH} :=
          { toFun := fun p => ⟨p.val.1, p.val.2, by
              apply Function.Embedding.ext; intro a; exact (p.prop a).symm⟩
            invFun := fun q => ⟨(q.1, q.2.1), fun a =>
              (congrFun (congrArg DFunLike.coe q.2.prop) a).symm⟩
            left_inv := fun p => by apply Subtype.ext; rfl
            right_inv := fun q => by cases q; rfl }
        rw [Fintype.card_congr eP, Fintype.card_sigma]
        have h2 : ∀ cH : H.Coloring (Fin m),
            Fintype.card {cB : B.Coloring (Fin m) // resB cB = resH cH} = d :=
          fun cH => hfib_eq (resH cH) φ₀
        simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      simp only [Nat.card_eq_fintype_card, hBcard, hPcard]
      ring
    · have : IsEmpty (H.Coloring (Fin m)) := ⟨fun cH => hEmb ⟨resH cH⟩⟩
      have : IsEmpty Pairs := ⟨fun p => hEmb ⟨resH p.val.1⟩⟩
      simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      simp
  · intro hlt
    have hno : ¬ Nonempty (SH ↪ Fin m) := by
      rintro ⟨f⟩
      have := Fintype.card_le_of_injective f f.injective
      rw [hcardSH, Fintype.card_fin] at this
      omega
    have : IsEmpty (H.Coloring (Fin m)) := ⟨fun cH => hno ⟨resH cH⟩⟩
    have : IsEmpty Pairs := ⟨fun p => hno ⟨resH p.val.1⟩⟩
    simp [Nat.card_eq_fintype_card]

private lemma chromPoly_glue_of_factor {h b n s : ℕ}
    {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
    {pH pB qB : Polynomial ℝ}
    (hGlue : ZhangDongP6.Glue H B s G)
    (hpH : ZhangDongP6.IsChromaticPolynomial H pH)
    (hpB : ZhangDongP6.IsChromaticPolynomial B pB)
    (hfac : pB = fallingPoly s * qB) :
    ZhangDongP6.IsChromaticPolynomial G (pH * qB) := by
  intro k
  have ⟨hcnt, hzero⟩ := card_coloring_glue hGlue k.succ
  by_cases hsm : s ≤ k.succ
  · have hdesc_pos : (0 : ℝ) < (k.succ.descFactorial s : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hsm
    have hdesc_ne : (k.succ.descFactorial s : ℝ) ≠ 0 := ne_of_gt hdesc_pos
    have hcnt_r : (Nat.card (G.Coloring (Fin k.succ)) : ℝ) * (k.succ.descFactorial s : ℝ) =
        (Nat.card (H.Coloring (Fin k.succ)) : ℝ) * (Nat.card (B.Coloring (Fin k.succ)) : ℝ) := by
      exact_mod_cast hcnt
    have heq : (pH * qB).eval (k.succ : ℝ) * (k.succ.descFactorial s : ℝ) =
        (Nat.card (G.Coloring (Fin k.succ)) : ℝ) * (k.succ.descFactorial s : ℝ) := by
      rw [hcnt_r, ← hpH k, ← hpB k, hfac, Polynomial.eval_mul, Polynomial.eval_mul,
          fallingPoly_eval_nat]
      ring
    exact mul_right_cancel₀ hdesc_ne heq
  · have hlt : k.succ < s := not_le.mp hsm
    have ⟨hG0, hH0⟩ := hzero hlt
    rw [Polynomial.eval_mul, hpH k, hH0, hG0]
    simp

-- Part 2: Clique number, connectedness, and edge counts

private lemma cliqueNum_glue {h b n s : ℕ}
    {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
    (hGlue : ZhangDongP6.Glue H B s G) :
    G.cliqueNum = max H.cliqueNum B.cliqueNum := by
  obtain ⟨i, j, hcov, _, hclH, hclB, hadj⟩ := hGlue
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    rw [← hS.2]
    by_cases hSubI : (S : Set (Fin n)) ⊆ Set.range i
    · let SH : Finset (Fin h) := Finset.univ.filter (fun a => i a ∈ S)
      have hcard : SH.card = S.card := by
        apply Finset.card_bij (fun a _ => i a)
        · intro a ha; exact (Finset.mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h; exact i.injective h
        · intro v hv
          obtain ⟨a, rfl⟩ := hSubI hv
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv⟩, rfl⟩
      have hcl : H.IsClique (SH : Set (Fin h)) := by
        intro a₁ ha₁ a₂ ha₂ hne
        have h1 : i a₁ ∈ S := (Finset.mem_filter.mp ha₁).2
        have h2 : i a₂ ∈ S := (Finset.mem_filter.mp ha₂).2
        have hadjG : G.Adj (i a₁) (i a₂) := hS.1 h1 h2 (fun h => hne (i.injective h))
        rw [hadj] at hadjG
        rcases hadjG with ⟨c₁, c₂, hc₁, hc₂, hc⟩ | ⟨x₁, x₂, hx₁, hx₂, _⟩
        · rw [← i.injective hc₁, ← i.injective hc₂]; exact hc
        · exact hclH ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hne
      exact le_trans (hcard ▸ hcl.card_le_cliqueNum) (le_max_left _ _)
    · obtain ⟨v₀, hv₀S, hv₀ni⟩ := Set.not_subset.mp hSubI
      have hSubJ : (S : Set (Fin n)) ⊆ Set.range j := by
        intro v hvS
        by_cases hveq : v = v₀
        · subst hveq
          have hmem : v ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
          exact hmem.resolve_left hv₀ni
        · have hadjG : G.Adj v v₀ := hS.1 hvS hv₀S hveq
          rw [hadj] at hadjG
          rcases hadjG with ⟨_, a', _, ha', _⟩ | ⟨x, _, hx, _, _⟩
          · exact False.elim (hv₀ni ⟨a', ha'⟩)
          · exact ⟨x, hx⟩
      let SB : Finset (Fin b) := Finset.univ.filter (fun x => j x ∈ S)
      have hcard : SB.card = S.card := by
        apply Finset.card_bij (fun x _ => j x)
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact j.injective h
        · intro v hv
          obtain ⟨x, rfl⟩ := hSubJ hv
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩, rfl⟩
      have hcl : B.IsClique (SB : Set (Fin b)) := by
        intro x₁ hx₁ x₂ hx₂ hne
        have h1 : j x₁ ∈ S := (Finset.mem_filter.mp hx₁).2
        have h2 : j x₂ ∈ S := (Finset.mem_filter.mp hx₂).2
        have hadjG : G.Adj (j x₁) (j x₂) := hS.1 h1 h2 (fun h => hne (j.injective h))
        rw [hadj] at hadjG
        rcases hadjG with ⟨a₁, a₂, ha₁, ha₂, _⟩ | ⟨c₁, c₂, hc₁, hc₂, hc⟩
        · exact hclB ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hne
        · rw [← j.injective hc₁, ← j.injective hc₂]; exact hc
      exact le_trans (hcard ▸ hcl.card_le_cliqueNum) (le_max_right _ _)
  · apply max_le
    · obtain ⟨SH, hSH⟩ := H.exists_isNClique_cliqueNum
      rw [← hSH.2]
      have hcl : G.IsClique ((SH.map i : Finset (Fin n)) : Set (Fin n)) := by
        intro u hu v hv huv
        rw [Finset.coe_map] at hu hv
        obtain ⟨a₁, ha₁, rfl⟩ := hu
        obtain ⟨a₂, ha₂, rfl⟩ := hv
        rw [hadj]
        left
        exact ⟨a₁, a₂, rfl, rfl, hSH.1 ha₁ ha₂ (fun h => huv (congrArg i h))⟩
      simpa [Finset.card_map] using hcl.card_le_cliqueNum
    · obtain ⟨SB, hSB⟩ := B.exists_isNClique_cliqueNum
      rw [← hSB.2]
      have hcl : G.IsClique ((SB.map j : Finset (Fin n)) : Set (Fin n)) := by
        intro u hu v hv huv
        rw [Finset.coe_map] at hu hv
        obtain ⟨x₁, hx₁, rfl⟩ := hu
        obtain ⟨x₂, hx₂, rfl⟩ := hv
        rw [hadj]
        right
        exact ⟨x₁, x₂, rfl, rfl, hSB.1 hx₁ hx₂ (fun h => huv (congrArg j h))⟩
      simpa [Finset.card_map] using hcl.card_le_cliqueNum

private lemma cliqueNum_top (b : ℕ) : (⊤ : SimpleGraph (Fin b)).cliqueNum = b := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (⊤ : SimpleGraph (Fin b)).exists_isNClique_cliqueNum
    rw [← hS.2]
    exact le_trans (Finset.card_le_univ S) (by simp)
  · have hcl : (⊤ : SimpleGraph (Fin b)).IsClique ((Finset.univ : Finset (Fin b)) : Set (Fin b)) :=
      fun _ _ _ _ hne => hne
    simpa using hcl.card_le_cliqueNum

private lemma mod_succ_cases (a b m : ℕ) (ha : a < m) (_hb : b < m)
    (h : (a + 1) % m = b) : (a + 1 = b) ∨ (a + 1 = m ∧ b = 0) := by
  by_cases hlt : a + 1 < m
  · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
  · right
    have heq : a + 1 = m := by omega
    rw [heq, Nat.mod_self] at h
    exact ⟨heq, h.symm⟩

private lemma cliqueNum_oddCycle {m : ℕ} {G : SimpleGraph (Fin m)}
    (hC : ZhangDongP6.IsOddCycle G) : G.cliqueNum = 2 := by
  obtain ⟨hm5, _, e, he⟩ := hC
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    rw [← hS.2]
    by_contra hgt
    have h3 : 3 ≤ S.card := by omega
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :
        ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hu; omega : 0 < (S.erase u).card)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        have h1 := Finset.card_erase_of_mem hu
        have h2 := Finset.card_erase_of_mem hv
        omega : 0 < ((S.erase u).erase v).card)
      exact ⟨u, hu, v, (Finset.mem_erase.mp hv).2, w,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2,
        (Finset.mem_erase.mp hv).1.symm,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1.symm,
        (Finset.mem_erase.mp hw).1.symm⟩
    have h1 := (he u v).mp (hS.1 hu hv huv)
    have h2 := (he u w).mp (hS.1 hu hw huw)
    have h3' := (he v w).mp (hS.1 hv hw hvw)
    have hu_lt := (e u).isLt
    have hv_lt := (e v).isLt
    have hw_lt := (e w).isLt
    have h1' : ((e u).val + 1 = (e v).val ∨ ((e u).val + 1 = m ∧ (e v).val = 0)) ∨
        ((e v).val + 1 = (e u).val ∨ ((e v).val + 1 = m ∧ (e u).val = 0)) :=
      h1.imp (mod_succ_cases _ _ m hu_lt hv_lt) (mod_succ_cases _ _ m hv_lt hu_lt)
    have h2' : ((e u).val + 1 = (e w).val ∨ ((e u).val + 1 = m ∧ (e w).val = 0)) ∨
        ((e w).val + 1 = (e u).val ∨ ((e w).val + 1 = m ∧ (e u).val = 0)) :=
      h2.imp (mod_succ_cases _ _ m hu_lt hw_lt) (mod_succ_cases _ _ m hw_lt hu_lt)
    have h3'' : ((e v).val + 1 = (e w).val ∨ ((e v).val + 1 = m ∧ (e w).val = 0)) ∨
        ((e w).val + 1 = (e v).val ∨ ((e w).val + 1 = m ∧ (e v).val = 0)) :=
      h3'.imp (mod_succ_cases _ _ m hv_lt hw_lt) (mod_succ_cases _ _ m hw_lt hv_lt)
    omega
  · let u0 : Fin m := e.symm ⟨0, by omega⟩
    let u1 : Fin m := e.symm ⟨1, by omega⟩
    have hne : u0 ≠ u1 := fun h => by
      have := congrArg e h
      simp [u0, u1] at this
    have hadj01 : G.Adj u0 u1 := by
      rw [he]
      left
      simp [u0, u1, Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hcl : G.IsClique (({u0, u1} : Finset (Fin m)) : Set (Fin m)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                 Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hadj01
      · exact hadj01.symm
      · exact False.elim (hxy rfl)
    have hcard : ({u0, u1} : Finset (Fin m)).card = 2 := Finset.card_pair hne
    have := hcl.card_le_cliqueNum; rw [hcard] at this; exact this

private lemma connected_oddCycle {m : ℕ} {G : SimpleGraph (Fin m)}
    (hC : ZhangDongP6.IsOddCycle G) : G.Connected := by
  obtain ⟨hm5, _, e, he⟩ := hC
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices h0 : ∀ k : ℕ, (hk : k < m) → G.Reachable (e.symm ⟨0, by omega⟩) (e.symm ⟨k, hk⟩) by
    have h1 := h0 (e u).val (e u).isLt
    have h2 := h0 (e v).val (e v).isLt
    simpa using h1.symm.trans h2
  intro k
  induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro hk
    have hadj : G.Adj (e.symm ⟨k, by omega⟩) (e.symm ⟨k + 1, hk⟩) := by
      rw [he]
      left
      simp [Nat.mod_eq_of_lt hk]
    exact (ih (by omega)).trans hadj.reachable

private lemma connected_glue {h b n s : ℕ}
    {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
    (hGlue : ZhangDongP6.Glue H B s G) (hs : 1 ≤ s)
    (hH : H.Connected) (hB : B.Connected) : G.Connected := by
  obtain ⟨i, j, hcov, hcard_s, _, _, hadj⟩ := hGlue
  have hnonempty_inter : Nonempty {v : Fin n // v ∈ Set.range i ∩ Set.range j} := by
    by_contra h
    have : IsEmpty {v : Fin n // v ∈ Set.range i ∩ Set.range j} := not_nonempty_iff.mp h
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hcard_s
    omega
  obtain ⟨⟨v₀, ⟨a₀, ha₀⟩, ⟨x₀, hx₀⟩⟩⟩ := hnonempty_inter
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hwalkH : ∀ a₁ a₂ : Fin h, H.Reachable a₁ a₂ → G.Reachable (i a₁) (i a₂) := by
    intro a₁ a₂ hr
    obtain ⟨w⟩ := hr
    exact ⟨w.map ⟨i, fun huv => (hadj _ _).mpr (Or.inl ⟨_, _, rfl, rfl, huv⟩)⟩⟩
  have hwalkB : ∀ x₁ x₂ : Fin b, B.Reachable x₁ x₂ → G.Reachable (j x₁) (j x₂) := by
    intro x₁ x₂ hr
    obtain ⟨w⟩ := hr
    exact ⟨w.map ⟨j, fun huv => (hadj _ _).mpr (Or.inr ⟨_, _, rfl, rfl, huv⟩)⟩⟩
  have hv₀ : ∀ v : Fin n, G.Reachable v₀ v := by
    intro v
    have hmem : v ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
    rcases hmem with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · rw [← ha₀]; exact hwalkH a₀ a (hH a₀ a)
    · rw [← hx₀]; exact hwalkB x₀ x (hB x₀ x)
  exact SimpleGraph.Connected.mk fun u v => (hv₀ u).symm.trans (hv₀ v)

private lemma nat_card_edgeSet_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma edgeSet_oddCycle {m : ℕ} {G : SimpleGraph (Fin m)}
    (hC : ZhangDongP6.IsOddCycle G) : Nat.card G.edgeSet = m := by
  classical
  obtain ⟨hm5, _, e, he⟩ := hC
  rw [nat_card_edgeSet_eq_card_edgeFinset]
  let f : Fin m → Sym2 (Fin m) := fun k =>
    s(e.symm k, e.symm ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have hf_eq : G.edgeFinset = Finset.univ.image f := by
    ext s
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
    constructor
    · intro hs
      induction s using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := hs
        rw [he] at huv
        rcases huv with h1 | h2
        · refine ⟨e u, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          have hveq : (⟨((e u).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = e v := Fin.ext h1
          rw [hveq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        · refine ⟨e v, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          have hueq : (⟨((e v).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = e u := Fin.ext h2
          rw [hueq, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]
    · rintro ⟨k, _, rfl⟩
      dsimp only [f]
      rw [SimpleGraph.mem_edgeSet, he]
      left
      simp
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    dsimp only [f] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact e.symm.injective h1
    · have ha : (k₂.val + 1) % m = k₁.val := (congrArg Fin.val (e.symm.injective h1)).symm
      have hb : (k₁.val + 1) % m = k₂.val := congrArg Fin.val (e.symm.injective h2)
      have h1c := mod_succ_cases k₂.val k₁.val m k₂.isLt k₁.isLt ha
      have h2c := mod_succ_cases k₁.val k₂.val m k₁.isLt k₂.isLt hb
      omega
  rw [hf_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_vertices_and_edges_glue {h b n s : ℕ}
    {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
    (hGlue : ZhangDongP6.Glue H B s G) (hs : s = 1 ∨ s = 2) :
    n + s = h + b ∧
    Nat.card G.edgeSet + (if s = 1 then 0 else 1) = Nat.card H.edgeSet + Nat.card B.edgeSet := by
  classical
  obtain ⟨i, j, hcov, hcard_s, hclH, hclB, hadj⟩ := hGlue
  let SI : Finset (Fin n) := Finset.univ.image i
  let SJ : Finset (Fin n) := Finset.univ.image j
  have hSI : SI.card = h := by rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, Fintype.card_fin]
  have hSJ : SJ.card = b := by rw [Finset.card_image_of_injective _ j.injective, Finset.card_univ, Fintype.card_fin]
  have hU : SI ∪ SJ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true, SI, SJ]
    have hmem : v ∈ Set.range i ∪ Set.range j := by rw [hcov]; trivial
    exact hmem
  have hInter_card : (SI ∩ SJ).card = s := by
    rw [← hcard_s, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨v, by
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, SI, SJ] at hv
          exact hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, by
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, SI, SJ]
          exact hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hVert : n + s = h + b := by
    have := Finset.card_union_add_card_inter SI SJ
    rw [hU, Finset.card_univ, Fintype.card_fin, hInter_card, hSI, hSJ] at this
    exact this
  refine ⟨hVert, ?_⟩
  rw [nat_card_edgeSet_eq_card_edgeFinset, nat_card_edgeSet_eq_card_edgeFinset,
      nat_card_edgeSet_eq_card_edgeFinset]
  let EH : Finset (Sym2 (Fin n)) := H.edgeFinset.image (Sym2.map i)
  let EB : Finset (Sym2 (Fin n)) := B.edgeFinset.image (Sym2.map j)
  have hEH : EH.card = H.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective i.injective)
  have hEB : EB.card = B.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective j.injective)
  have hEU : G.edgeFinset = EH ∪ EB := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_union]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, hadj]
      simp only [EH, EB, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro (⟨a, a', rfl, rfl, haa'⟩ | ⟨x, x', rfl, rfl, hxx'⟩)
        · left; exact ⟨s(a, a'), haa', rfl⟩
        · right; exact ⟨s(x, x'), hxx', rfl⟩
      · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
        · left
          induction e' using Sym2.ind with
          | _ a a' =>
            change s(i a, i a') = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a, a', rfl, rfl, he'⟩
            · exact ⟨a', a, rfl, rfl, he'.symm⟩
        · right
          induction e' using Sym2.ind with
          | _ x x' =>
            change s(j x, j x') = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨x, x', rfl, rfl, he'⟩
            · exact ⟨x', x, rfl, rfl, he'.symm⟩
  have hEdgeInter : (EH ∩ EB).card = if s = 1 then 0 else 1 := by
    rcases hs with rfl | rfl
    · simp only [ite_true]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_inter] at he
      obtain ⟨eH, heH, rfl⟩ := Finset.mem_image.mp he.1
      obtain ⟨eB, heB, heq⟩ := Finset.mem_image.mp he.2
      induction eH using Sym2.ind with
      | _ a₁ a₂ =>
        induction eB using Sym2.ind with
        | _ x₁ x₂ =>
          have hne : a₁ ≠ a₂ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heH)
          change s(j x₁, j x₂) = s(i a₁, i a₂) at heq
          rw [Sym2.eq_iff] at heq
          have hv1 : i a₁ ∈ SI ∩ SJ := by
            rw [Finset.mem_inter]
            refine ⟨Finset.mem_image_of_mem i (Finset.mem_univ _), ?_⟩
            rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩
            · rw [← h1]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
            · rw [← h1]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
          have hv2 : i a₂ ∈ SI ∩ SJ := by
            rw [Finset.mem_inter]
            refine ⟨Finset.mem_image_of_mem i (Finset.mem_univ _), ?_⟩
            rcases heq with ⟨_, h2⟩ | ⟨h2, _⟩
            · rw [← h2]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
            · rw [← h2]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
          have heq12 : i a₁ = i a₂ := Finset.card_le_one.mp (le_of_eq hInter_card) (i a₁) hv1 (i a₂) hv2
          exact hne (i.injective heq12)
    · simp only [show (2 : ℕ) ≠ 1 by omega, ite_false]
      obtain ⟨v₁, v₂, hvne, hpair⟩ := Finset.card_eq_two.mp hInter_card
      have hv1 : v₁ ∈ SI ∩ SJ := by rw [hpair]; simp
      have hv2 : v₂ ∈ SI ∩ SJ := by rw [hpair]; simp
      obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv1).1
      obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv1).2
      obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv2).1
      obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv2).2
      have ha_ne : a₁ ≠ a₂ := fun h => hvne (by rw [← ha₁, ← ha₂, h])
      have hx_ne : x₁ ≠ x₂ := fun h => hvne (by rw [← hx₁, ← hx₂, h])
      have hsub_eq : EH ∩ EB = {s(v₁, v₂)} := by
        ext e
        rw [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨eH, heH, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨eB, heB, heq⟩ := Finset.mem_image.mp h2
          induction eH using Sym2.ind with
          | _ c₁ c₂ =>
            induction eB using Sym2.ind with
            | _ y₁ y₂ =>
              have hne : c₁ ≠ c₂ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heH)
              change s(j y₁, j y₂) = s(i c₁, i c₂) at heq
              change s(i c₁, i c₂) = s(v₁, v₂)
              rw [Sym2.eq_iff] at heq ⊢
              have hm1 : i c₁ ∈ SI ∩ SJ := by
                rw [Finset.mem_inter]
                refine ⟨Finset.mem_image_of_mem i (Finset.mem_univ _), ?_⟩
                rcases heq with ⟨hl, _⟩ | ⟨_, hl⟩
                · rw [← hl]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
                · rw [← hl]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
              have hm2 : i c₂ ∈ SI ∩ SJ := by
                rw [Finset.mem_inter]
                refine ⟨Finset.mem_image_of_mem i (Finset.mem_univ _), ?_⟩
                rcases heq with ⟨_, hr⟩ | ⟨hr, _⟩
                · rw [← hr]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
                · rw [← hr]; exact Finset.mem_image_of_mem j (Finset.mem_univ _)
              rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
              · exact False.elim (hne (i.injective (h1'.trans h2'.symm)))
              · left; exact ⟨h1', h2'⟩
              · right; exact ⟨h1', h2'⟩
              · exact False.elim (hne (i.injective (h1'.trans h2'.symm)))
        · rintro rfl
          refine ⟨Finset.mem_image.mpr ⟨s(a₁, a₂), ?_, ?_⟩,
                  Finset.mem_image.mpr ⟨s(x₁, x₂), ?_, ?_⟩⟩
          · rw [SimpleGraph.mem_edgeFinset]
            exact hclH ⟨x₁, by rw [hx₁, ha₁]⟩ ⟨x₂, by rw [hx₂, ha₂]⟩ ha_ne
          · simp [ha₁, ha₂]
          · rw [SimpleGraph.mem_edgeFinset]
            exact hclB ⟨a₁, by rw [ha₁, hx₁]⟩ ⟨a₂, by rw [ha₂, hx₂]⟩ hx_ne
          · simp [hx₁, hx₂]
      rw [hsub_eq, Finset.card_singleton]
  have := Finset.card_union_add_card_inter EH EB
  rw [← hEU, hEH, hEB, hEdgeInter] at this
  exact this

-- Part 3: Algebraic log-concavity and odd-cycle polynomial factors

private noncomputable def oddCycleS (r : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range r, (Polynomial.X - 1) ^ (2 * j)

private lemma oddCycleS_mul (r : ℕ) :
    Polynomial.X * (Polynomial.X - 2) * oddCycleS r = (Polynomial.X - 1) ^ (2 * r) - 1 := by
  unfold oddCycleS
  have h1 : (Polynomial.X : Polynomial ℝ) * (Polynomial.X - 2) = (Polynomial.X - 1) ^ 2 - 1 := by ring
  rw [h1]
  have h2 : ∑ j ∈ Finset.range r, ((Polynomial.X : Polynomial ℝ) - 1) ^ (2 * j) =
      ∑ j ∈ Finset.range r, (((Polynomial.X : Polynomial ℝ) - 1) ^ 2) ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul]
  rw [h2, mul_comm, geom_sum_mul, ← pow_mul]

private lemma oddCycle_poly_factor_one (r : ℕ) :
    (Polynomial.X - 1) ^ (2 * r + 1) - (Polynomial.X - 1) =
      fallingPoly 1 * ((Polynomial.X - 1) * (Polynomial.X - 2) * oddCycleS r) := by
  rw [fallingPoly_one]
  have h := oddCycleS_mul r
  calc (Polynomial.X - 1) ^ (2 * r + 1) - (Polynomial.X - 1)
      = (Polynomial.X - 1) * ((Polynomial.X - 1) ^ (2 * r) - 1) := by ring
    _ = (Polynomial.X - 1) * (Polynomial.X * (Polynomial.X - 2) * oddCycleS r) := by rw [← h]
    _ = Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X - 2) * oddCycleS r) := by ring

private lemma oddCycle_poly_factor_two (r : ℕ) :
    (Polynomial.X - 1) ^ (2 * r + 1) - (Polynomial.X - 1) =
      fallingPoly 2 * ((Polynomial.X - 2) * oddCycleS r) := by
  rw [fallingPoly_two]
  have h := oddCycleS_mul r
  calc (Polynomial.X - 1) ^ (2 * r + 1) - (Polynomial.X - 1)
      = (Polynomial.X - 1) * ((Polynomial.X - 1) ^ (2 * r) - 1) := by ring
    _ = (Polynomial.X - 1) * (Polynomial.X * (Polynomial.X - 2) * oddCycleS r) := by rw [← h]
    _ = Polynomial.X * (Polynomial.X - 1) * ((Polynomial.X - 2) * oddCycleS r) := by ring

private lemma oddCycleS_eval_at_one (r : ℕ) (hr : 1 ≤ r) :
    (oddCycleS r).eval 1 = 1 := by
  unfold oddCycleS
  rw [Polynomial.eval_finsetSum]
  have h0 : (0 : ℕ) ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
               sub_self]
    exact zero_pow (by omega)
  · intro h; exact False.elim (h h0)

private lemma oddCycleS_eval_at_two (r : ℕ) :
    (oddCycleS r).eval 2 = (r : ℝ) := by
  unfold oddCycleS
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ j ∈ Finset.range r, (((Polynomial.X : Polynomial ℝ) - 1) ^ (2 * j)).eval 2 = 1 := by
    intro j _; norm_num
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma oddCycle_R_eval (r : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ((Polynomial.X - 2) * oddCycleS r).eval x = ((x - 1) ^ (2 * r) - 1) / x := by
  have h := congrArg (Polynomial.eval x) (oddCycleS_mul r)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
             Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at h ⊢
  rw [eq_div_iff hx]
  linarith

private lemma oddCycle_Q_eval (r : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ((Polynomial.X - 1) * (Polynomial.X - 2) * oddCycleS r).eval x =
      (x - 1) * ((x - 1) ^ (2 * r) - 1) / x := by
  have h := oddCycle_R_eval r x hx
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
             Polynomial.eval_one, Polynomial.eval_ofNat] at h ⊢
  rw [mul_assoc, h]
  ring

private lemma pow_convex_sum (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    2 * t ^ k ≤ (t - 1) ^ k + (t + 1) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (t - 1) ^ k ≤ (t + 1) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : (t - 1) ^ (k + 1) + (t + 1) ^ (k + 1) =
        t * ((t - 1) ^ k + (t + 1) ^ k) + ((t + 1) ^ k - (t - 1) ^ k) := by ring
    rw [h2, pow_succ']
    nlinarith

private lemma oddCycle_R_log_concave (k : ℕ) (hk : 4 ≤ k) (x : ℝ) (hx : 3 ≤ x) :
    let R (y : ℝ) : ℝ := ((y - 1) ^ k - 1) / y
    0 ≤ R (x - 1) ∧ 0 < R x ∧ 0 < R (x + 1) ∧
      R (x - 1) * R (x + 1) < (R x) ^ 2 := by
  intro R
  have ht : 2 ≤ x - 1 := by linarith
  have h1 : 0 ≤ (x - 2) ^ k - 1 := by
    have : (1 : ℝ) ^ k ≤ (x - 2) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    linarith [one_pow (M := ℝ) k]
  have h2 : 0 < (x - 1) ^ k - 1 := by
    have : (1 : ℝ) ^ k < (x - 1) ^ k := pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
    linarith [one_pow (M := ℝ) k]
  have h3 : 0 < x ^ k - 1 := by
    have : (1 : ℝ) ^ k < x ^ k := pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
    linarith [one_pow (M := ℝ) k]
  refine ⟨div_nonneg (by rw [show x - 1 - 1 = x - 2 by ring]; exact h1) (by linarith),
          div_pos h2 (by linarith),
          div_pos (by rw [show x + 1 - 1 = x by ring]; exact h3) (by linarith), ?_⟩
  dsimp only [R]
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x + 1 := by linarith
  rw [show x - 1 - 1 = x - 2 by ring, show x + 1 - 1 = x by ring]
  rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (mul_pos hx1 hx2) (pow_pos hx0 2)]
  set t : ℝ := x - 1
  have htx : x = t + 1 := by ring
  rw [htx, show t + 1 - 2 = t - 1 by ring, show t + 1 + 1 = t + 2 by ring]
  have hconv : 2 * t ^ k ≤ (t - 1) ^ k + (t + 1) ^ k := pow_convex_sum k t (by linarith)
  have hprod_le : ((t - 1) ^ k - 1) * ((t + 1) ^ k - 1) ≤ (t ^ 2 - 1) ^ k - 2 * t ^ k + 1 := by
    have hmul : (t - 1) ^ k * (t + 1) ^ k = (t ^ 2 - 1) ^ k := by
      rw [← mul_pow]; congr 1; ring
    nlinarith
  have hdiff_ge : (t ^ 2) ^ (k - 1) ≤ (t ^ 2) ^ k - (t ^ 2 - 1) ^ k := by
    have hgeo : (t ^ 2) ^ k - (t ^ 2 - 1) ^ k =
        (t ^ 2 - (t ^ 2 - 1)) * ∑ j ∈ Finset.range k, (t ^ 2) ^ j * (t ^ 2 - 1) ^ (k - 1 - j) := by
      rw [mul_comm]; exact (geom_sum₂_mul (t ^ 2) (t ^ 2 - 1) k).symm
    rw [hgeo]
    have h1eq : t ^ 2 - (t ^ 2 - 1) = 1 := by ring
    rw [h1eq, one_mul]
    have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ (t ^ 2) ^ j * (t ^ 2 - 1) ^ (k - 1 - j) := by
      intro j _
      exact mul_nonneg (pow_nonneg (by nlinarith) j) (pow_nonneg (by nlinarith) _)
    have hle := Finset.single_le_sum hnonneg hmem
    simpa [Nat.sub_self] using hle
  have hsq : (t ^ 2) ^ k = (t ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hsq1 : (t ^ 2) ^ (k - 1) * t ^ 2 = (t ^ k) ^ 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega, hsq]
  have hkey : (t ^ k - 1) ^ 2 < (t + 1) ^ 2 * ((t ^ 2) ^ k - (t ^ 2 - 1) ^ k) := by
    have htk_pos : 0 < t ^ k := pow_pos (by linarith) k
    have htk1 : (t ^ k - 1) ^ 2 < (t ^ k) ^ 2 := by nlinarith
    have h1' : (t ^ 2) ^ (k - 1) * (t + 1) ^ 2 ≥ (t ^ 2) ^ (k - 1) * t ^ 2 := by
      apply mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg (by nlinarith) _)
    have h2' : (t + 1) ^ 2 * ((t ^ 2) ^ k - (t ^ 2 - 1) ^ k) ≥ (t + 1) ^ 2 * (t ^ 2) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hdiff_ge (by nlinarith)
    linarith [htk1, h1', h2', hsq1]
  have hmul_le : ((t - 1) ^ k - 1) * ((t + 1) ^ k - 1) * (t + 1) ^ 2 ≤
      ((t ^ 2 - 1) ^ k - 2 * t ^ k + 1) * (t + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hprod_le (by nlinarith)
  have hid : ((t ^ k - 1) ^ 2 * (t * (t + 2))) - ((t ^ 2 - 1) ^ k - 2 * t ^ k + 1) * (t + 1) ^ 2 =
      (t + 1) ^ 2 * ((t ^ 2) ^ k - (t ^ 2 - 1) ^ k) - (t ^ k - 1) ^ 2 := by
    rw [hsq]; ring
  linarith

private lemma oddCycle_Q_log_concave (k : ℕ) (hk : 4 ≤ k) (x : ℝ) (hx : 3 ≤ x) :
    let Q (y : ℝ) : ℝ := (y - 1) * ((y - 1) ^ k - 1) / y
    0 ≤ Q (x - 1) ∧ 0 < Q x ∧ 0 < Q (x + 1) ∧
      Q (x - 1) * Q (x + 1) < (Q x) ^ 2 := by
  intro Q
  have hR := oddCycle_R_log_concave k hk x hx
  rcases hR with ⟨hR1, hR2, hR3, hRlc⟩
  have hQeq : ∀ y : ℝ, Q y = (y - 1) * (((y - 1) ^ k - 1) / y) := fun y => by
    dsimp only [Q]; ring
  rw [hQeq, hQeq, hQeq]
  have h1 : 0 ≤ (x - 1 - 1) * (((x - 1 - 1) ^ k - 1) / (x - 1)) :=
    mul_nonneg (by linarith) hR1
  have h2 : 0 < (x - 1) * (((x - 1) ^ k - 1) / x) :=
    mul_pos (by linarith) hR2
  have h3 : 0 < (x + 1 - 1) * (((x + 1 - 1) ^ k - 1) / (x + 1)) :=
    mul_pos (by linarith) hR3
  refine ⟨h1, h2, h3, ?_⟩
  have hlin : (x - 1 - 1) * (x + 1 - 1) < (x - 1) ^ 2 := by nlinarith
  have hR13_nn : 0 ≤ (((x - 1 - 1) ^ k - 1) / (x - 1)) * (((x + 1 - 1) ^ k - 1) / (x + 1)) :=
    mul_nonneg hR1 (le_of_lt hR3)
  have hstep1 : ((x - 1 - 1) * (((x - 1 - 1) ^ k - 1) / (x - 1))) *
      ((x + 1 - 1) * (((x + 1 - 1) ^ k - 1) / (x + 1))) =
      ((x - 1 - 1) * (x + 1 - 1)) *
      ((((x - 1 - 1) ^ k - 1) / (x - 1)) * (((x + 1 - 1) ^ k - 1) / (x + 1))) := by ring
  have hstep2 : ((x - 1) * (((x - 1) ^ k - 1) / x)) ^ 2 =
      (x - 1) ^ 2 * (((x - 1) ^ k - 1) / x) ^ 2 := by ring
  rw [hstep1, hstep2]
  calc ((x - 1 - 1) * (x + 1 - 1)) *
        ((((x - 1 - 1) ^ k - 1) / (x - 1)) * (((x + 1 - 1) ^ k - 1) / (x + 1)))
      ≤ (x - 1) ^ 2 * ((((x - 1 - 1) ^ k - 1) / (x - 1)) * (((x + 1 - 1) ^ k - 1) / (x + 1))) :=
        mul_le_mul_of_nonneg_right (le_of_lt hlin) hR13_nn
    _ < (x - 1) ^ 2 * (((x - 1) ^ k - 1) / x) ^ 2 :=
        mul_lt_mul_of_pos_left hRlc (pow_pos (by linarith) 2)

private lemma mul_log_concave {a1 a2 a3 b1 b2 b3 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (halc : a1 * a3 < a2 ^ 2)
    (hb1 : 0 ≤ b1) (hb2 : 0 < b2) (hb3 : 0 < b3) (hblc : b1 * b3 < b2 ^ 2) :
    0 ≤ a1 * b1 ∧ 0 < a2 * b2 ∧ 0 < a3 * b3 ∧
      (a1 * b1) * (a3 * b3) < (a2 * b2) ^ 2 := by
  refine ⟨mul_nonneg ha1 hb1, mul_pos ha2 hb2, mul_pos ha3 hb3, ?_⟩
  have h1 : (a1 * b1) * (a3 * b3) = (a1 * a3) * (b1 * b3) := by ring
  have h2 : (a2 * b2) ^ 2 = a2 ^ 2 * b2 ^ 2 := by ring
  rw [h1, h2]
  calc (a1 * a3) * (b1 * b3)
      ≤ a2 ^ 2 * (b1 * b3) := mul_le_mul_of_nonneg_right (le_of_lt halc) (mul_nonneg hb1 (le_of_lt hb3))
    _ < a2 ^ 2 * b2 ^ 2 := mul_lt_mul_of_pos_left hblc (pow_pos ha2 2)

-- Part 4: Inductions for Mixed and Cycles

private lemma mixed_prop {n : ℕ} {G : SimpleGraph (Fin n)} (hM : ZhangDongP6.Mixed n G) :
    ∃ p : Polynomial ℝ, ZhangDongP6.IsChromaticPolynomial G p ∧
      ∀ x : ℝ, 3 ≤ x → (G.cliqueNum : ℝ) ≤ x →
        0 ≤ p.eval (x - 1) ∧ 0 < p.eval x ∧ 0 < p.eval (x + 1) ∧
          p.eval (x - 1) * p.eval (x + 1) < (p.eval x) ^ 2 := by
  induction hM with
  | vertex =>
    refine ⟨Polynomial.X, chromPoly_bot_one, fun x hx _ => ?_⟩
    simp only [Polynomial.eval_X]
    refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩
  | @attachComplete h b n s H G hMH hs hsb hGlue ih =>
    obtain ⟨pH, hpH, hHlc⟩ := ih
    let extra : Polynomial ℝ :=
      Finset.prod (Finset.Ico s b) (fun r => Polynomial.X - Polynomial.C (r : ℝ))
    have hfall : fallingPoly b = fallingPoly s * extra := by
      unfold fallingPoly extra
      have hsplit : Finset.range b = Finset.range s ∪ Finset.Ico s b := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_union]
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
      omega
    have hpG : ZhangDongP6.IsChromaticPolynomial G (pH * extra) :=
      chromPoly_glue_of_factor hGlue hpH (chromPoly_top b) hfall
    refine ⟨pH * extra, hpG, fun x hx hxcl => ?_⟩
    have hclG : G.cliqueNum = max H.cliqueNum b := by
      rw [cliqueNum_glue hGlue, cliqueNum_top]
    have hxH : (H.cliqueNum : ℝ) ≤ x := by
      have : H.cliqueNum ≤ G.cliqueNum := hclG ▸ le_max_left _ _
      exact le_trans (Nat.cast_le.mpr this) hxcl
    have hxb : (b : ℝ) ≤ x := by
      have : b ≤ G.cliqueNum := hclG ▸ le_max_right _ _
      exact le_trans (Nat.cast_le.mpr this) hxcl
    have h1 := hHlc x hx hxH
    have hextra : 0 ≤ extra.eval (x - 1) ∧ 0 < extra.eval x ∧ 0 < extra.eval (x + 1) ∧
        extra.eval (x - 1) * extra.eval (x + 1) < (extra.eval x) ^ 2 := by
      have hne : (Finset.Ico s b).Nonempty := Finset.nonempty_Ico.mpr hsb
      have hterm : ∀ r ∈ Finset.Ico s b,
          0 ≤ (x - 1 - (r : ℝ)) ∧ 0 < (x - (r : ℝ)) ∧ 0 < (x + 1 - (r : ℝ)) ∧
          (x - 1 - (r : ℝ)) * (x + 1 - (r : ℝ)) < (x - (r : ℝ)) ^ 2 := by
        intro r hr
        have hrb : r + 1 ≤ b := (Finset.mem_Ico.mp hr).2
        have hr_le : (r : ℝ) + 1 ≤ x := le_trans (by exact_mod_cast hrb) hxb
        refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩
      unfold extra
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine ⟨Finset.prod_nonneg (fun r hr => (hterm r hr).1),
              Finset.prod_pos (fun r hr => (hterm r hr).2.1),
              Finset.prod_pos (fun r hr => (hterm r hr).2.2.1), ?_⟩
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      have hprod_lt : ∀ (T : Finset ℕ), T.Nonempty → (∀ r ∈ T, r ∈ Finset.Ico s b) →
          ∏ r ∈ T, ((x - 1 - (r : ℝ)) * (x + 1 - (r : ℝ))) < ∏ r ∈ T, (x - (r : ℝ)) ^ 2 := by
        intro T hT
        induction hT using Finset.Nonempty.cons_induction with
        | singleton a =>
          intro ha
          simp only [Finset.prod_singleton]
          exact (hterm a (ha a (Finset.mem_singleton_self a))).2.2.2
        | cons a U haU hU ihU =>
          intro hsub
          rw [Finset.prod_cons, Finset.prod_cons]
          have ha := hterm a (hsub a (Finset.mem_cons_self a U))
          have hU' := ihU (fun r hr => hsub r (Finset.mem_cons_of_mem hr))
          have h1nn : 0 ≤ (x - 1 - (a : ℝ)) * (x + 1 - (a : ℝ)) := mul_nonneg ha.1 (le_of_lt ha.2.2.1)
          have h2nn : 0 ≤ ∏ r ∈ U, ((x - 1 - (r : ℝ)) * (x + 1 - (r : ℝ))) :=
            Finset.prod_nonneg (fun r hr =>
              mul_nonneg (hterm r (hsub r (Finset.mem_cons_of_mem hr))).1
                (le_of_lt (hterm r (hsub r (Finset.mem_cons_of_mem hr))).2.2.1))
          have h3pos : 0 < (x - (a : ℝ)) ^ 2 := pow_pos ha.2.1 2
          calc ((x - 1 - (a : ℝ)) * (x + 1 - (a : ℝ))) * ∏ r ∈ U, ((x - 1 - (r : ℝ)) * (x + 1 - (r : ℝ)))
              ≤ (x - (a : ℝ)) ^ 2 * ∏ r ∈ U, ((x - 1 - (r : ℝ)) * (x + 1 - (r : ℝ))) :=
                mul_le_mul_of_nonneg_right (le_of_lt ha.2.2.2) h2nn
            _ < (x - (a : ℝ)) ^ 2 * ∏ r ∈ U, (x - (r : ℝ)) ^ 2 :=
                mul_lt_mul_of_pos_left hU' h3pos
      exact hprod_lt (Finset.Ico s b) hne (fun _ hr => hr)
    simp only [Polynomial.eval_mul]
    exact mul_log_concave h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      hextra.1 hextra.2.1 hextra.2.2.1 hextra.2.2.2
  | @attachCycle h b n s H B G hMH hOdd hs hGlue ih =>
    obtain ⟨pH, hpH, hHlc⟩ := ih
    have ⟨hb5, hbOdd, _⟩ := hOdd
    obtain ⟨r, hr_eq⟩ := hbOdd
    have hr2 : 2 ≤ r := by omega
    have hclG : G.cliqueNum = max H.cliqueNum 2 := by
      rw [cliqueNum_glue hGlue, cliqueNum_oddCycle hOdd]
    have hpB := chromPoly_oddCycle hOdd
    rcases hs with rfl | rfl
    · let qB : Polynomial ℝ := (Polynomial.X - 1) * (Polynomial.X - 2) * oddCycleS r
      have hfac : (Polynomial.X - 1) ^ b - (Polynomial.X - 1) = fallingPoly 1 * qB := by
        rw [hr_eq]; exact oddCycle_poly_factor_one r
      have hpG : ZhangDongP6.IsChromaticPolynomial G (pH * qB) :=
        chromPoly_glue_of_factor hGlue hpH hpB hfac
      refine ⟨pH * qB, hpG, fun x hx hxcl => ?_⟩
      have hxH : (H.cliqueNum : ℝ) ≤ x := by
        have : H.cliqueNum ≤ G.cliqueNum := hclG ▸ le_max_left _ _
        exact le_trans (Nat.cast_le.mpr this) hxcl
      have h1 := hHlc x hx hxH
      have hQ := oddCycle_Q_log_concave (2 * r) (by omega) x hx
      have hq1 : qB.eval (x - 1) = (x - 1 - 1) * ((x - 1 - 1) ^ (2 * r) - 1) / (x - 1) :=
        oddCycle_Q_eval r (x - 1) (by linarith)
      have hq2 : qB.eval x = (x - 1) * ((x - 1) ^ (2 * r) - 1) / x :=
        oddCycle_Q_eval r x (by linarith)
      have hq3 : qB.eval (x + 1) = (x + 1 - 1) * ((x + 1 - 1) ^ (2 * r) - 1) / (x + 1) :=
        oddCycle_Q_eval r (x + 1) (by linarith)
      simp only [Polynomial.eval_mul]
      rw [hq1, hq2, hq3]
      exact mul_log_concave h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
    · let qB : Polynomial ℝ := (Polynomial.X - 2) * oddCycleS r
      have hfac : (Polynomial.X - 1) ^ b - (Polynomial.X - 1) = fallingPoly 2 * qB := by
        rw [hr_eq]; exact oddCycle_poly_factor_two r
      have hpG : ZhangDongP6.IsChromaticPolynomial G (pH * qB) :=
        chromPoly_glue_of_factor hGlue hpH hpB hfac
      refine ⟨pH * qB, hpG, fun x hx hxcl => ?_⟩
      have hxH : (H.cliqueNum : ℝ) ≤ x := by
        have : H.cliqueNum ≤ G.cliqueNum := hclG ▸ le_max_left _ _
        exact le_trans (Nat.cast_le.mpr this) hxcl
      have h1 := hHlc x hx hxH
      have hR := oddCycle_R_log_concave (2 * r) (by omega) x hx
      have hq1 : qB.eval (x - 1) = ((x - 1 - 1) ^ (2 * r) - 1) / (x - 1) :=
        oddCycle_R_eval r (x - 1) (by linarith)
      have hq2 : qB.eval x = ((x - 1) ^ (2 * r) - 1) / x :=
        oddCycle_R_eval r x (by linarith)
      have hq3 : qB.eval (x + 1) = ((x + 1 - 1) ^ (2 * r) - 1) / (x + 1) :=
        oddCycle_R_eval r (x + 1) (by linarith)
      simp only [Polynomial.eval_mul]
      rw [hq1, hq2, hq3]
      exact mul_log_concave h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hR.1 hR.2.1 hR.2.2.1 hR.2.2.2

private lemma cycles_prop {n : ℕ} {G : SimpleGraph (Fin n)} (hC : ZhangDongP6.Cycles n G) :
    G.Connected ∧ G.cliqueNum = 2 ∧ n ≤ Nat.card G.edgeSet ∧
    ∃ (p : Polynomial ℝ) (k : ℕ) (A B : Polynomial ℝ),
      let c := Nat.card G.edgeSet + 1 - n
      ZhangDongP6.IsChromaticPolynomial G p ∧
      1 ≤ k ∧ k ≤ c ∧
      p = (Polynomial.X - 2) ^ c * A ∧ 0 < A.eval 2 ∧
      p = (Polynomial.X - 1) ^ k * B ∧ 0 < (-1 : ℝ) ^ c * B.eval 1 ∧
      (∀ y : ℝ, 1 < y → y < 2 → 0 < (-1 : ℝ) ^ c * p.eval y) ∧
      (∀ x : ℝ, 3 ≤ x →
        0 ≤ p.eval (x - 1) ∧ 0 < p.eval x ∧ 0 < p.eval (x + 1) ∧
          p.eval (x - 1) * p.eval (x + 1) < (p.eval x) ^ 2) := by
  induction hC with
  | @cycle m G hOdd =>
    have ⟨hm5, hmOdd, _⟩ := hOdd
    obtain ⟨r, hr_eq⟩ := hmOdd
    have hr2 : 2 ≤ r := by omega
    have hedge : Nat.card G.edgeSet = m := edgeSet_oddCycle hOdd
    have hc : Nat.card G.edgeSet + 1 - m = 1 := by omega
    refine ⟨connected_oddCycle hOdd, cliqueNum_oddCycle hOdd, by omega, ?_⟩
    let p : Polynomial ℝ := (Polynomial.X - 1) ^ m - (Polynomial.X - 1)
    let A : Polynomial ℝ := Polynomial.X * (Polynomial.X - 1) * oddCycleS r
    let B : Polynomial ℝ := (Polynomial.X - 1) ^ (2 * r) - 1
    refine ⟨p, 1, A, B, chromPoly_oddCycle hOdd, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc, pow_one]
      have hfac := oddCycle_poly_factor_one r
      rw [fallingPoly_one] at hfac
      dsimp only [p, A]
      rw [hr_eq, hfac]
      ring
    · dsimp only [A]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                 Polynomial.eval_one, oddCycleS_eval_at_two]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      nlinarith
    · rw [pow_one]
      dsimp only [p, B]
      rw [hr_eq]
      ring
    · rw [hc]
      dsimp only [B]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
                 sub_self, zero_pow (by omega : 2 * r ≠ 0)]
      norm_num
    · intro y hy1 hy2
      rw [hc]
      dsimp only [p]
      simp only [pow_one, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hlt : (y - 1) ^ m < (y - 1) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (by omega)
      rw [pow_one] at hlt
      linarith
    · intro x hx
      have hQ := oddCycle_Q_log_concave (2 * r) (by omega) x hx
      have hlin : 0 ≤ (x - 1) ∧ 0 < x ∧ 0 < (x + 1) ∧ (x - 1) * (x + 1) < x ^ 2 :=
        ⟨by linarith, by linarith, by linarith, by nlinarith⟩
      have hpeq : ∀ y : ℝ, y ≠ 0 → p.eval y = y * ((y - 1) * ((y - 1) ^ (2 * r) - 1) / y) := by
        intro y hy
        dsimp only [p]
        rw [hr_eq]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        field_simp [hy]
        ring
      rw [hpeq (x - 1) (by linarith), hpeq x (by linarith), hpeq (x + 1) (by linarith)]
      exact mul_log_concave hlin.1 hlin.2.1 hlin.2.2.1 hlin.2.2.2 hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
  | @attach h b n s H B G hCH hOdd hs hGlue ih =>
    obtain ⟨hHconn, hHcl, hHedge, pH, kH, AH, BH, hpH, hkH1, hkHc,
            hpHA, hAH2, hpHB, hBH1, hHsign, hHlc⟩ := ih
    have ⟨hb5, hbOdd, _⟩ := hOdd
    obtain ⟨r, hr_eq⟩ := hbOdd
    have hr2 : 2 ≤ r := by omega
    have hBedge : Nat.card B.edgeSet = b := edgeSet_oddCycle hOdd
    have ⟨hVert, hEdge⟩ := card_vertices_and_edges_glue hGlue hs
    have hGedge_ge : n ≤ Nat.card G.edgeSet := by
      rcases hs with rfl | rfl
      · simp only [ite_true] at hEdge; omega
      · simp only [show (2 : ℕ) ≠ 1 by omega, ite_false] at hEdge; omega
    have hcG : Nat.card G.edgeSet + 1 - n = (Nat.card H.edgeSet + 1 - h) + 1 := by
      rcases hs with rfl | rfl
      · simp only [ite_true] at hEdge; omega
      · simp only [show (2 : ℕ) ≠ 1 by omega, ite_false] at hEdge; omega
    have hGconn : G.Connected :=
      connected_glue hGlue (by rcases hs with rfl | rfl <;> omega) hHconn (connected_oddCycle hOdd)
    have hGcl : G.cliqueNum = 2 := by
      rw [cliqueNum_glue hGlue, hHcl, cliqueNum_oddCycle hOdd]
      rfl
    refine ⟨hGconn, hGcl, hGedge_ge, ?_⟩
    have hpB := chromPoly_oddCycle hOdd
    rcases hs with rfl | rfl
    · let qB : Polynomial ℝ := (Polynomial.X - 1) * (Polynomial.X - 2) * oddCycleS r
      have hfac : (Polynomial.X - 1) ^ b - (Polynomial.X - 1) = fallingPoly 1 * qB := by
        rw [hr_eq]; exact oddCycle_poly_factor_one r
      have hpG : ZhangDongP6.IsChromaticPolynomial G (pH * qB) :=
        chromPoly_glue_of_factor hGlue hpH hpB hfac
      let AG : Polynomial ℝ := AH * ((Polynomial.X - 1) * oddCycleS r)
      let BG : Polynomial ℝ := BH * ((Polynomial.X - 2) * oddCycleS r)
      refine ⟨pH * qB, kH + 1, AG, BG, hpG, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcG, pow_succ]
        dsimp only [AG, qB]
        rw [hpHA]
        ring
      · dsimp only [AG]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                   Polynomial.eval_one, oddCycleS_eval_at_two]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        nlinarith
      · rw [pow_succ]
        dsimp only [BG, qB]
        rw [hpHB]
        ring
      · rw [hcG, pow_succ]
        dsimp only [BG]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                   Polynomial.eval_ofNat, oddCycleS_eval_at_one r (by omega)]
        linarith
      · intro y hy1 hy2
        rw [hcG, pow_succ, Polynomial.eval_mul]
        have hqy : qB.eval y = (y - 1) * ((y - 1) ^ (2 * r) - 1) / y :=
          oddCycle_Q_eval r y (by linarith)
        have hqy_neg : qB.eval y < 0 := by
          rw [hqy]
          have hpow : (y - 1) ^ (2 * r) < 1 :=
            pow_lt_one₀ (by linarith) (by linarith) (by omega)
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have hHy := hHsign y hy1 hy2
        have : (-1 : ℝ) ^ (Nat.card H.edgeSet + 1 - h) * (-1) * (pH.eval y * qB.eval y) =
            ((-1 : ℝ) ^ (Nat.card H.edgeSet + 1 - h) * pH.eval y) * (-qB.eval y) := by ring
        rw [this]
        exact mul_pos hHy (by linarith)
      · intro x hx
        have h1 := hHlc x hx
        have hQ := oddCycle_Q_log_concave (2 * r) (by omega) x hx
        simp only [Polynomial.eval_mul]
        rw [oddCycle_Q_eval r (x - 1) (by linarith),
            oddCycle_Q_eval r x (by linarith),
            oddCycle_Q_eval r (x + 1) (by linarith)]
        exact mul_log_concave h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
    · let qB : Polynomial ℝ := (Polynomial.X - 2) * oddCycleS r
      have hfac : (Polynomial.X - 1) ^ b - (Polynomial.X - 1) = fallingPoly 2 * qB := by
        rw [hr_eq]; exact oddCycle_poly_factor_two r
      have hpG : ZhangDongP6.IsChromaticPolynomial G (pH * qB) :=
        chromPoly_glue_of_factor hGlue hpH hpB hfac
      let AG : Polynomial ℝ := AH * oddCycleS r
      let BG : Polynomial ℝ := BH * qB
      refine ⟨pH * qB, kH, AG, BG, hpG, hkH1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcG, pow_succ]
        dsimp only [AG, qB]
        rw [hpHA]
        ring
      · dsimp only [AG]
        simp only [Polynomial.eval_mul, oddCycleS_eval_at_two]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        exact mul_pos hAH2 hr_pos
      · dsimp only [BG]
        rw [hpHB]
        ring
      · rw [hcG, pow_succ]
        dsimp only [BG, qB]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                   Polynomial.eval_ofNat, oddCycleS_eval_at_one r (by omega)]
        linarith
      · intro y hy1 hy2
        rw [hcG, pow_succ, Polynomial.eval_mul]
        have hqy : qB.eval y = ((y - 1) ^ (2 * r) - 1) / y :=
          oddCycle_R_eval r y (by linarith)
        have hqy_neg : qB.eval y < 0 := by
          rw [hqy]
          have hpow : (y - 1) ^ (2 * r) < 1 :=
            pow_lt_one₀ (by linarith) (by linarith) (by omega)
          exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hHy := hHsign y hy1 hy2
        have : (-1 : ℝ) ^ (Nat.card H.edgeSet + 1 - h) * (-1) * (pH.eval y * qB.eval y) =
            ((-1 : ℝ) ^ (Nat.card H.edgeSet + 1 - h) * pH.eval y) * (-qB.eval y) := by ring
        rw [this]
        exact mul_pos hHy (by linarith)
      · intro x hx
        have h1 := hHlc x hx
        have hR := oddCycle_R_log_concave (2 * r) (by omega) x hx
        simp only [Polynomial.eval_mul]
        rw [oddCycle_R_eval r (x - 1) (by linarith),
            oddCycle_R_eval r x (by linarith),
            oddCycle_R_eval r (x + 1) (by linarith)]
        exact mul_log_concave h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hR.1 hR.2.1 hR.2.2.1 hR.2.2.2

theorem wishpool_solution : wishpool_target_prop := by
  intro n G p _ hp
  constructor
  · intro hM hcl3 x hx
    obtain ⟨p', hp', hlc⟩ := mixed_prop hM
    have hpeq : p = p' := isChromaticPolynomial_unique hp hp'
    rw [hpeq]
    have hx3 : 3 ≤ x := le_trans (by exact_mod_cast hcl3) hx
    exact (hlc x hx3 hx).2.2.2
  · intro hC
    obtain ⟨hconn, hcl2, hedge_ge, p', k, A, B, hp', hk1, hkc,
            hpA, hA2, hpB, hB1, hsign, hlc3⟩ := cycles_prop hC
    have hpeq : p = p' := isChromaticPolynomial_unique hp hp'
    rw [hpeq]
    refine ⟨hconn, hcl2, ?_⟩
    set c : ℕ := Nat.card G.edgeSet + 1 - n
    have hc1 : 1 ≤ c := by omega
    constructor
    · intro hall
      by_contra hnotodd
      have heven : Even c := Nat.not_odd_iff_even.mp hnotodd
      have hB1_pos : 0 < B.eval 1 := by
        rw [heven.neg_one_pow, one_mul] at hB1
        exact hB1
      have hp3_pos : 0 < p'.eval 3 := (hlc3 3 le_rfl).2.1
      -- As eps -> 0+, B(1 + eps) * p'(3 + eps) -> B(1) * p'(3) > 0,
      -- while eps^(2*c - k) * A(2 + eps)^2 -> 0 (since 2*c - k >= c >= 1 > 0).
      let f : ℝ → ℝ := fun ε => B.eval (1 + ε) * p'.eval (3 + ε) -
        ε ^ (2 * c - k) * (A.eval (2 + ε)) ^ 2
      have hf_cont : Continuous f := by
        dsimp only [f]
        fun_prop
      have hf0 : 0 < f 0 := by
        dsimp only [f]
        rw [add_zero, add_zero, zero_pow (by omega : 2 * c - k ≠ 0), zero_mul, sub_zero]
        exact mul_pos hB1_pos hp3_pos
      have hnhds : ∀ᶠ ε in nhds (0 : ℝ), 0 < f ε :=
        (hf_cont.tendsto 0).eventually (lt_mem_nhds hf0)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδpos, hδ⟩ := hnhds
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_lt : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hfε : 0 < f ε := hδ hε_lt
      have hle := hall (2 + ε) (by linarith)
      have h1 : p'.eval (2 + ε - 1) = ε ^ k * B.eval (1 + ε) := by
        rw [show 2 + ε - 1 = 1 + ε by ring, hpB]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                   Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_left]
      have h2 : (p'.eval (2 + ε)) ^ 2 = ε ^ k * (ε ^ (2 * c - k) * (A.eval (2 + ε)) ^ 2) := by
        rw [hpA]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                   Polynomial.eval_X, Polynomial.eval_ofNat, add_sub_cancel_left]
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show k + (2 * c - k) = c * 2 by omega]
      have h3 : p'.eval (2 + ε + 1) = p'.eval (3 + ε) := by ring_nf
      rw [h1, h2, h3] at hle
      have hεk_pos : 0 < ε ^ k := pow_pos hε_pos k
      have hmul_pos : 0 < ε ^ k * f ε := mul_pos hεk_pos hfε
      dsimp only [f] at hmul_pos
      linarith
    · intro hodd x hx
      by_cases hx3 : 3 ≤ x
      · exact le_of_lt (hlc3 x hx3).2.2.2
      · by_cases hx2 : x = 2
        · subst hx2
          have hp2 : p'.eval 2 = 0 := by
            rw [hpA]
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                       Polynomial.eval_X, Polynomial.eval_ofNat, sub_self,
                       zero_pow (by omega : c ≠ 0), zero_mul]
          have hp1 : p'.eval (2 - 1) = 0 := by
            rw [show (2 : ℝ) - 1 = 1 by norm_num, hpB]
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                       Polynomial.eval_X, Polynomial.eval_one, sub_self,
                       zero_pow (by omega : k ≠ 0), zero_mul]
          rw [hp2, hp1]
          norm_num
        · have hx_gt2 : 2 < x := lt_of_le_of_ne hx (Ne.symm hx2)
          have hx_lt3 : x < 3 := not_le.mp hx3
          have hneg : p'.eval (x - 1) < 0 := by
            have hs := hsign (x - 1) (by linarith) (by linarith)
            rw [hodd.neg_one_pow] at hs
            linarith
          have hpos : 0 < p'.eval (x + 1) := (hlc3 (x + 1) (by linarith)).2.1
          have hprod : p'.eval (x - 1) * p'.eval (x + 1) < 0 := mul_neg_of_neg_of_pos hneg hpos
          have hsq : 0 ≤ (p'.eval x) ^ 2 := sq_nonneg _
          linarith
