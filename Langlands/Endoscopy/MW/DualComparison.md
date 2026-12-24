# The pinned comparison on complex duals

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.11 p. 16, pass from the common pinned object to a common
$L$-group and twisted $L$-space. `DualComparisonStatement` isolates the
functoriality of the complex dual group needed for this passage. It uses
arbitrary finite reduced integral based data in the universes of
`Langlands.Ngo.complexDual`.

For a based equivalence $e:D\to E$, the coweight map in `RootPairing.Equiv`
runs from $Y_E$ to $Y_D$. There is a unique isomorphism of the actual
Chevalley pinnings of the two dual groups which pulls back each torus
character by that map and has the same permutation of indices as $e$.
Here `ComparesDual` expresses the character identity as an equality of
morphisms of group schemes. The identity and composites satisfy the same
prescription. On complex torus sections it gives precomposition, so the
formula also applies on the coroot annihilator. A pair of based
automorphisms intertwined by $e$ yields intertwined pinned automorphisms
of the complex duals.

This is a derived comparison. It uses exchange of the two lattices as in
`Langlands.Endoscopy.DualRootDatum` and the unique lift of a based
equivalence to a pinned isomorphism. The equalities for torus sections and
the outer action use the coordinates of `Langlands.Ngo.Endoscopy.Pinned`.
