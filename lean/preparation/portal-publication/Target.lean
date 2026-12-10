import Mathlib

/-- The two embedded pieces cover the vertices and meet in an s-vertex clique. -/
def ZhangDongP6.Glue {h b n : ℕ} (H : SimpleGraph (Fin h)) (B : SimpleGraph (Fin b))
    (s : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (i : Fin h ↪ Fin n) (j : Fin b ↪ Fin n),
    Set.range i ∪ Set.range j = Set.univ ∧
    Nat.card {v : Fin n // v ∈ Set.range i ∩ Set.range j} = s ∧
    H.IsClique {a | i a ∈ Set.range j} ∧
    B.IsClique {b | j b ∈ Set.range i} ∧
    ∀ u v, G.Adj u v ↔
      (∃ a a', i a = u ∧ i a' = v ∧ H.Adj a a') ∨
      (∃ b b', j b = u ∧ j b' = v ∧ B.Adj b b')

/-- Graphs isomorphic to a simple odd cycle of length at least five. -/
def ZhangDongP6.IsOddCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  5 ≤ n ∧ Odd n ∧
    ∃ e : Fin n ≃ Fin n, ∀ u v, G.Adj u v ↔
      ((e u).val + 1) % n = (e v).val ∨ ((e v).val + 1) % n = (e u).val

inductive ZhangDongP6.Mixed : (n : ℕ) → SimpleGraph (Fin n) → Prop
  | vertex : ZhangDongP6.Mixed 1 ⊥
  | attachComplete {h b n s : ℕ} {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} :
      ZhangDongP6.Mixed h H → 1 ≤ s → s < b →
        ZhangDongP6.Glue H (⊤ : SimpleGraph (Fin b)) s G → ZhangDongP6.Mixed n G
  | attachCycle {h b n s : ℕ} {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)}
      {G : SimpleGraph (Fin n)} :
      ZhangDongP6.Mixed h H → ZhangDongP6.IsOddCycle B → (s = 1 ∨ s = 2) →
        ZhangDongP6.Glue H B s G → ZhangDongP6.Mixed n G

inductive ZhangDongP6.Cycles : (n : ℕ) → SimpleGraph (Fin n) → Prop
  | cycle {n : ℕ} {G : SimpleGraph (Fin n)} :
      ZhangDongP6.IsOddCycle G → ZhangDongP6.Cycles n G
  | attach {h b n s : ℕ} {H : SimpleGraph (Fin h)} {B : SimpleGraph (Fin b)}
      {G : SimpleGraph (Fin n)} :
      ZhangDongP6.Cycles h H → ZhangDongP6.IsOddCycle B → (s = 1 ∨ s = 2) →
        ZhangDongP6.Glue H B s G → ZhangDongP6.Cycles n G

/-- Positive integer evaluations characterize the ordinary chromatic polynomial. -/
def ZhangDongP6.IsChromaticPolynomial {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, p.eval (k.succ : ℝ) = (Nat.card (G.Coloring (Fin k.succ)) : ℝ)

/-- Two graph classes for the real clique threshold in Zhang and Dong's Problem 6. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℝ),
    2 ≤ n → ZhangDongP6.IsChromaticPolynomial G p →
      (ZhangDongP6.Mixed n G → 3 ≤ G.cliqueNum →
        ∀ x : ℝ, (G.cliqueNum : ℝ) ≤ x →
          p.eval (x - 1) * p.eval (x + 1) < (p.eval x) ^ 2) ∧
      (ZhangDongP6.Cycles n G →
        G.Connected ∧ G.cliqueNum = 2 ∧
          ((∀ x : ℝ, 2 ≤ x → p.eval (x - 1) * p.eval (x + 1) ≤ (p.eval x) ^ 2) ↔
            Odd (Nat.card G.edgeSet + 1 - n)))
