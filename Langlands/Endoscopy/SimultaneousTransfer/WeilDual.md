# Weil action on the dual of the centralizer torus

For the inverse pairing in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.1–2, pp. 28–33, a comparison with
local Tate duality uses a map from a Weil complex to a dual torus. This
module gives the action and deduces a criterion for making the comparison.

Let $T$ be a torus over a nonarchimedean local field $F$ of characteristic
zero. Write $\rho$ for the Galois action on $X_*(T)$ and $\pi$ for the
local Weil projection. On $\widehat T=\operatorname{Hom}(X_*(T),\mathbb C^\times)$,
`torusWeilAction` acts by precomposition with $\rho(\pi(w)^{-1})$.
The construction uses `Data.SL2EllipticTorus.latticeDualAction`, which
works for general lattices.

`exists_weil_action` proves that $\rho\circ\pi$ and $\rho$ have the same
image. The lattice continuity theorem supplies a finite extension whose
fixing subgroup acts trivially. Each left coset of this open subgroup
meets the dense image of $\pi$. Taking the inverse of a Weil lift of the
lattice action in the contragredient formula now gives `weil_fixed_iff`.
Thus the Weil fixed points coincide with `LocalDuality.fixedDual`.

For a Weil complex $Y=[U\to V]$, `WeilProjection` consists of an
equivariant homomorphism $q:V\to\widehat T$ killing the differential.
It need not be surjective. A cycle $(a,v)$ yields the fixed point $q(v)$
by the cycle condition and the fixed point comparison. Multiplying by a
boundary leaves it unchanged since $q(d(u))=1$.

Suppose $j$ maps $T(\bar F)$ into the degree-zero kernel of a Galois
complex $X$ and $P$ pairs $X$ with $Y$. `WeilProjection.Adjoint` asks
that the map of classes induced by $j$ and the projection induced by $q$
are adjoint for the Tate pairing and $P$. Under this hypothesis,
`WeilProjection.character` applies `Weighted.descendedTate_restrict`.
The character on $H^1(F,T)$ defined by the cycle and $j$ equals the
Tate character of $q(v)$. No existence of adjoint projections for a
particular transfer datum is asserted here.
