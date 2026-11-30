# Weight coordinates of root points and their intrinsic Lie vectors

Lean module: `Langlands.GroupScheme.Rational.RootPointLieCoordinates`.

Let `G` be a smooth affine group over a field `k`, `i : S → G` a homomorphism from a split torus,
`a ≠ 0` a character without higher multiples among the relative roots
(`HasNoHigherRoots i a`), and `j : U → G` a representative of the root subgroup `U_a`
(`(subgroup i a).IsRepresentedBy j`). The Library identifies the rational points of `U_a` with
the weight space `𝔤_a` by the intrinsic map `rootPointLieEquiv` (module
`Langlands.GroupScheme.Rational.RootPointLieEquiv`). This module expresses it in arbitrary
weight coordinates `e` on `U` (`IsWeightVectorCoordinates (subgroupAction i a j hj) a e`). The
results are internal.

- `toAdd_vectorAffineCoordinates_rationalCoeffEquiv he g`: for natural vector coordinates `e`,
  the coordinates of the point of `U` with coefficients in `k` attached to a rational point `g`
  (`GaloisPointComparison.rationalCoeffEquiv`) are `rationalCoordinateVector e g`. Proof: the
  identity-test point and the coefficient point differ by the isomorphism `ringTestSelfIso k`,
  and natural coordinates commute with it.
- `vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv`: for every rational
  point `g` of `U`, the Lie coordinates in `e` of the tangent vector of `U` that the
  differential of `j` (`representedRootLieEquiv`) sends to the intrinsic Lie vector of
  `j(g)` are the coordinates `rationalCoordinateVector e g` of `g`.

  Proof: `rootPointLieEquiv_eq_represented` and `representedRootPointLieEquiv_apply` write the
  intrinsic Lie vector as the differential of `j` applied to the point-to-Lie comparison
  `vectorPointLieEquiv` of the chosen coordinates `weightVectorCoordinatesOfNoHigherRoots`. By
  `vectorPointLieEquiv_eq_of_weight` this comparison does not depend on the weight coordinates,
  so it may be computed in `e`, where `vectorLieCoordinates_vectorPointLieEquiv` and the first
  lemma give the coordinates of `g`.
