# Proof of the pinning criterion on the dual torus

`Langlands.Endoscopy.MW.torusPinning` proves `TorusPinningStatement`.
Write $H$ for the canonical complex dual group. By `exists_lift_conj`,
conjugation by $g$ lifts along the closed embedding $R$ to a group scheme
automorphism $f$ of $H$. Injectivity on complex points and the prescribed
torus formula give the same action there as the pinned lift $b$, by
`dualPointAction_section`.

The automorphism $b f^{-1}$ fixes every point of the pinned torus, since
the given torus action is surjective. This equality on complex points is
an equality of morphisms on the torus by `hom_ext_rationalPoints`, using
smoothness to see that the torus is reduced.

An automorphism fixing the torus pointwise acts by the identity on its
character lattice. The identity belongs to the Weyl image, so
`SplitPinning.exists_adjointPoint_of_weylImage` realizes $b f^{-1}$ by
an adjoint point. Over the complex numbers this point lifts to a point
$y$ of $H$, and the lifted action is conjugation by $y$. Composition
with $f$ now gives the pinned action $b$ via the matrix $R(y)g$.
