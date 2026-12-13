# The λ-adic comparison for lisse reduction systems

`Langlands.Geometry.LambdaAdicRealization.lambdaAdicComparison` proves
`LambdaAdicComparisonStatement` from `Langlands.Geometry.LambdaAdicComparison`.
Let Ω be an algebraic closure of a finite field k. Let 𝒪 be a complete
discrete valuation ring of characteristic zero with fraction field K and
finite residue field of characteristic ℓ different from that of k.
For each coefficient presentation `P : CoefficientPresentation ℓ 𝒪 K`,
there exists `ComparisonData P (Ω := Ω)`.

The realization sends lisse reduction systems on separated schemes of finite
type over Ω to bounded constructible pro-étale complexes. On proper schemes,
the comparison identifies λ-adic étale cohomology with the cohomology of
the realization in nonnegative degrees. At geometric points, it identifies
the λ-adic stalk with the degree-zero stalk of the realization.

## Proof

Apply `lambdaAdicComparisonReduction` from `LambdaAdicComparisonReductionProof`.
The reduction uses three facts to instantiate `coherentComparison` from
`LambdaAdicCoherentComparison`.

* `lisseInverseImage` in `LisseInverseImageProof` gives preservation of
  lisse reduction systems under inverse image.
* `levelUnitsIso` in `LambdaAdicLevelUnits` gives the levelwise unit
  isomorphisms.
* `ambientBounded` in `LambdaAdicAmbientBounded` gives bounded
  constructibility of the ambient realization.

The resulting realization and both comparison isomorphisms use the same
pullback isomorphisms. Thus the reduction can copy the compatibility
equations for cohomological pullbacks, endomorphisms, finite geometric
torsor traces and stalk pullbacks directly into `ComparisonData`.

The remaining four fields follow independently. Using the boundedness
proof of this realization, `cohomologyNegativeStatement` in
`LambdaAdicCohomologyNegative` gives vanishing in negative degrees on
proper schemes, and `stalkOffZeroStatement` in `LambdaAdicStalkOffZero`
gives stalk vanishing in every nonzero degree. For proper schemes,
`cohomologyFiniteDimensionalStatement` in `LambdaAdicCohomologyFinite`
and `cohomologyEventuallyZero` in `CohomologyEventuallyZeroProof` give
finite dimensionality over K and vanishing in all sufficiently high
degrees for the λ-adic étale cohomology spaces.
