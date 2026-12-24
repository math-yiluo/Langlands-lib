# Compact restrictions and induction in stages

The maximal-step reduction in AGIKMS v3, §§2.1–2.3, compares an integral for a Weyl element in a Levi with the corresponding integral in the ambient group. This is part of the reduction of Theorem 1.8.1, p. 27, with the conventions of §1.7, pp. 24–26. This module gives the compact-picture identities used to continue the comparison in both split parameters.

For an outer pair $P$ and inner pairs $Q,S$ in its zero Levi $M$, write $F_g(m)=F(gm)$ for $m\in M$. For $w:Q\to S$, `targetSection` identifies the target of the ambient operator with the refined induction of $w\sigma$ at $(w\nu,\eta)$ by `ambient_parameter`. The underlying function is unchanged. `LevelAction J F H` means that $H_g=J(F_g)$ for every $g$, where $J$ intertwines the inner inductions at $\nu$ and $w\nu$.

* `level_kFinite` bounds the span of the inner compact orbit of $F_k$ by the image of the ambient compact orbit span of $F$. The compact element $j$ acts there by $kjk^{-1}$.
* `LevelAction.of_compact` decomposes $g=kman$ and uses `levelSection_mul` on both sections. Their equal outer parameters give the same scalar, and $J$ intertwines translation by $m^{-1}$.
* `level_flat` and `targetSection_flat` follow by comparing restrictions to the compact subgroups. `LevelAction.flat` holds when the outer parameter alone varies because `level_transport` gives the same exponential on both sides at each $g$.
* `level_inPicture` applies `level_eq` to the two Weyl integrals and changes both exponents back to the chosen compact pictures. It assumes the quotient equivalence preserves the measures and that the operators realize the integrals at the indicated parameter. No continuation of the operators or of the outer Jacquet integral is required here.
