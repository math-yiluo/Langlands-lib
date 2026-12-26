# Toral vectors after enlarging the splitting field

The module `Langlands.Endoscopy.Weighted.SplittingFieldVector` compares the
rational-structure Lie vector of a toral point of a Galois pinning over a field
`K` with the chart vector over the separable closure `Ω` of `F`, through an
isomorphism `φ : Ω ≃ₐ[F] K`.

Let `P : GaloisPinningData F K G` and let `U` be a toral point of
`pinningDatum P` with values in `K`.

- `sepValues φ P U` is `U` followed by `φ.symm`, a toral point with values in
  `Ω` (`sepValues_apply`).
- `sepPin_torus` and `sepPin_inclusion` say (by `rfl`) that the lifted pinning
  `sepPin φ P` of `Langlands.Endoscopy.Weighted.SplittingFieldLift` has the
  same torus and inclusion as `P`.
- `vec_toMul`: the vector `DiagramLieCoverTorus.vec P U` is the image under the
  torus inclusion of the base change comparison of the tangent vector
  `DiagramLieCoverTorus.tangent P U` (by `Lie.kernelBaseChangeEquiv_target`).
- `lift_sep`: moving this tangent vector to `Ω` along `φ.symm` gives the
  realization `toralCoordinate.lift` of the moved toral values in the
  characters `(sepDatum φ P).weightEquiv` of the lifted pinning. Both vectors
  have the same coordinates (`toralCoordinate.ext`): on the left this is
  `toralCoordinate_tower` of `Langlands.Endoscopy.Weighted.SplittingFieldTower`
  for the tower `F → K → Ω` given by `φ.symm`, together with
  `DiagramLieCoverTorus.coord_tangent`; on the right it is
  `toralCoordinate.lift_apply`.
- `vec_sep`: hence
  `lieKernelMapLinear G φ.symm (DiagramLieCoverTorus.vec P U)` equals
  `toralCoordinate.chartVector P.inclusion (sepPin φ P).isSplitTorus
  (sepDatum φ P).weightEquiv (sepValues φ P U)`, using `lieKernelMap_target`
  to move the scalar extension past the torus inclusion.

The torus of `P` is assumed affine over `F` (`IsAffineHom`), as
`toralCoordinate.lift` requires.
