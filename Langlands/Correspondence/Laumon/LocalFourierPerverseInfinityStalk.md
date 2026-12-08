# The stalk at `(∞, ∞')` for a perverse input tame at infinity

Module `Langlands.Correspondence.Laumon.LocalFourierPerverseInfinityStalk`. It imports
`FourierGenericConcentration`, `FourierEndFunctors`, `LocalFourierComparison`, `LocalTameFourier`
and `Langlands.Cohomology.HyperextSecondPage`.

## Setting

`K` is a bounded constructible complex on the affine line over a finite field `k`, with
coefficients `Λ = Profinite.padicAlgClRingObj ℓ` for a prime `ℓ ≠ char k`. `η_∞` is the punctured
henselian trait at infinity, and `V_K = (lineEndCohomologyFunctor k ℓ .infinity (-1)).obj K` is the
lisse sheaf `𝓗⁻¹(K)|η_∞`.

## Definitions

- `puncturedInfinityHomologyIso K`: the degree `-1` cohomology of the restriction of `K` to `η_∞`
  is the condensed model of `V_K`. It is the composite of
  `leftDerivedUpperStarHomologyIso`, the counit of `adicSheafEquivCondensedMod` and
  `upperStarCondensedModInverseIso`.
- `perverseInfinityRepresentative K hK`: for `K` perverse (`WeilComplex.IsCurvePerverse` of its
  Weil realization), this is a `LocalFourierRepresentative ℓ K V_K .infinityInfinity`, that is, the
  restriction of `K` to `η_∞` is identified with `V_K[1]`. The restriction is concentrated in
  degree `-1` (`isZero_homology_genericPullback_of_isCurvePerverse`), so it is isomorphic to its
  degree `-1` cohomology placed in degree `-1`
  (`HyperextSpectralSequence.isoSingleHomology`), and `puncturedInfinityHomologyIso` identifies
  that cohomology with `V_K`.

## Results

- `nonempty_globalStalk_iso_localFourierStalk`: assume `LocalFourierChartComparisonStatement`,
  Laumon's Lemme (2.4.2.1) (Laumon 1987, printed p. 162). For a phase `φ` and a representative
  `e : LocalFourierRepresentative ℓ K V φ`, degree `-1` of the stalk of the global vanishing
  cycles of `K` at the closed point of the chart of `φ` is isomorphic to
  `localFourierStalk ℓ ψ φ (localFourierInput ℓ V)`.
- `isZero_infinityInfinity_globalStalk_of_isTame`: assume `LocalFourierChartComparisonStatement`,
  `LocalFourierTameVanishingStatement` (Laumon's (2.5.3)) and `ψ ≠ 1`. Let `K` be perverse with
  `V_K` tame (`IsTameEndLisse`). Then degree `-1` of the stalk of the global vanishing cycles of
  `K` at `(∞, ∞')` is zero.

## Proofs

For `nonempty_globalStalk_iso_localFourierStalk`, the chart comparison statement gives a local
Fourier system `T`, a kernel identification `bc`, a chart exchange `t` and a shift comparison `θ`
such that the chart comparison `Θ = localFourierChartComparison ℓ ψ φ T bc K e' t θ` is an
isomorphism. Here `e'` is the shifted source isomorphism of `e`. The required isomorphism is
degree `-1` cohomology of the pullback of `Θ` to the strict point. That pullback is preceded by
the comparison `leftDerivedUpperStarCompOfEq` of pullbacks and followed by the stalk shift
`pointStalkShiftIso` and the degree shift `H⁻¹(C[2]) ≅ H¹(C)`.

For `isZero_infinityInfinity_globalStalk_of_isTame`, apply the first result to the phase
`(∞, ∞')` and to `perverseInfinityRepresentative K hK`. The tame vanishing statement shows that
`F^(∞,∞')(V_K)` is zero for tame `V_K`, and zero objects are preserved under isomorphism.
