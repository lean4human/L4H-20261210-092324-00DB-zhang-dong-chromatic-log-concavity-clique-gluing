# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chromatic Log-Concavity for Clique and Odd-Cycle Gluings (Zhang–Dong, Problem 6)

## Original statement

    Zhang and Dong ask for graph classes beyond chordal graphs in which the ordinary chromatic polynomial obeys
    $$
    P_G(x)^2\ge P_G(x-1)P_G(x+1)\qquad\text{for every real }x\ge\omega(G).
    $$
    Establish the following two gluing results.
    
    1. Start with one vertex. At each step, attach a complete graph $K_m$ along a clique $K_s$ with $1\le s<m$, or attach an odd cycle of length at least five along a vertex or an edge. For every resulting graph $G$ with $\omega(G)\ge 3$, prove the strict inequality $P_G(x)^2>P_G(x-1)P_G(x+1)$ for all real $x\ge\omega(G)$.
    2. Start with an odd cycle of length at least five and attach further odd cycles of length at least five along vertices or edges. Prove that every resulting graph $G$ is connected, that $\omega(G)=2$, and that the weak inequality holds for every real $x\ge 2$ if and only if the cycle rank $|E(G)|-|V(G)|+1$ is odd.

## Source or original work

    Meiqiao Zhang and Fengming Dong, A sharp form of Welsh’s log-concavity inequality for chromatic polynomials, arXiv:2611.32465v1 (24 November 2026). DOI 10.48550/arXiv.2611.32465. §5, Problem 6, printed p. 11 (PDF p. 11).

## Definitions and assumptions

    All graphs are finite and simple. The graph being tested has order $n=|V(G)|\ge 2$. The number $\omega(G)$ is the maximum size of a clique. For every positive integer $k$, $P_G(k)$ counts proper colorings from a palette of $k$ labelled colors. The unique polynomial with these values is evaluated over $\mathbb R$.
    
    In each gluing step the two pieces meet in exactly the shared clique. The other vertices of the piece being attached are new. The union has exactly the edges of the two pieces. Each construction uses finitely many attachments, possibly zero.
