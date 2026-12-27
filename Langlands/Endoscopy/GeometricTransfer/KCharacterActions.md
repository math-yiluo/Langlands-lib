# The two actions on a real character group and its points

This gives the single-degree calculation underlying the pairing in `KPhasePairing` for real character coordinates. It is an internal ingredient for the separation of rational classes in simultaneous transfer as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13.

`RealPhase.Characters` consists of an abelian group $M$ written multiplicatively and an involutive endomorphism $\tau$. For $a\in\operatorname{Hom}(M,\mathbb C^\times)$ and $x\in M$, `points` lets complex conjugation $\sigma$ act by
$$
 (\sigma a)(x)=\overline{a(\tau x)}.
$$
`twist` inflates the action $x\mapsto(\tau x)^{-1}$ to the real Weil group via the chosen projection. Thus the odd element $j$ acts by the involution followed by inversion. Both constructions are group actions because the nonidentity element of the real Galois group has square one and the two displayed operations are involutive.

`unitEvaluation` takes the phase of a character value. Since the phase of a conjugate equals the inverse phase, `adjoint` shows that applying $\sigma$ on points is adjoint to applying $j$ on characters. The formulas `points_comp` and `twist_map` give functoriality in opposite directions for homomorphisms commuting with the involutions.
