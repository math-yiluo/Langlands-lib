# Harris matrix realizations as representations of `⁰G` for `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisClozelRepresentation`, namespace
`Langlands.RealReductive`.

The module `Langlands.Representation.RealReductive.Bridge.HarrisClozelZeroGroup` identifies the
Harris norm-one group `HarrisUnitaryGroup n Unit ()`, its compact subgroup and its complex Lie
algebra with `⁰G`, the maximal compact subgroup and `ℂ ⊗_ℝ 𝔤` of the real reductive group
`clozelNoncompactZero n` (`⁰G` of `U(n - 1, 1)`). This module carries representations across
these identifications, in both directions. It relates

- Harris matrix realizations `T : HarrisMatrixRealRepresentation n Unit ()` (module
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket`): a Hilbert action of the Harris group with
  a Lie action `T.lie` on the compact-finite vectors that differentiates the action along the
  exponential curves, and
- Hilbert representations `δ` of the group of `clozelNoncompactZero n` with a Harish-Chandra
  module `(ρ, dπ)` on their Harish-Chandra space (`IsHarishChandraModuleOf`, module
  `Langlands.Representation.RealReductive.HarishChandraModule`), as in the general
  discrete-series parametrization `DiscreteSeriesParametrizationStatement`.

The constructions are internal to the Library: they move the same Hilbert space and the same
operators between the two descriptions of the group.

## Transfer of the group action

- `harrisClozelAction δ`: the action `g ↦ δ(clozelNoncompactUnitaryZeroGroupEquiv n g)` of the
  Harris group on `δ.Space` (`harrisClozelAction_apply`).
- `harrisClozelRepresentation T`: the Hilbert representation of the group of
  `clozelNoncompactZero n` on `T.Space` with action `T.action` composed with the inverse
  isomorphism. `harrisClozelAction_harrisClozelRepresentation T` says that transferring back gives
  `T.action`, by definition.
- `harrisClozelRepresentation_isIrreducible T` and
  `isTopologicallyIrreducible_harrisClozelAction hδ`: irreducibility passes in both directions,
  since the closed invariant subspaces are the same.
- `harrisClozelRepresentation_isEquivalent_iff T T'`: `harrisClozelRepresentation T` and
  `harrisClozelRepresentation T'` are equivalent exactly when `T` and `T'` are, by the same
  continuous linear isomorphism.
- `mem_kFiniteVectors_clozelNoncompactZero_iff δ v`: `v` is `K`-finite for the maximal compact
  subgroup of `clozelNoncompactZero n` exactly when it is a finite vector of the compact action
  `harrisMatrixCompactAction n Unit () (harrisClozelAction δ)`. This is
  `FiniteVectors.isFiniteVector_comp_iff` along `harrisClozelCompactEquiv n`.
- `isUnitary_of_isUnitaryOnZeroGroup hδ`: unitarity on `⁰G` of `clozelNoncompactZero n` is
  unitarity, since `⁰G` of `clozelNoncompactZero n` is the whole group.
- `isDiscreteSeries_clozelNoncompactZero_iff δ μ`: for a measure `μ` on the Harris group,
  `IsDiscreteSeries (clozelNoncompactZero n) δ (μ.map (harrisClozelZeroEquiv n))` holds exactly
  when the matrix test `IsHarrisMatrixDiscreteSeries n Unit () (harrisClozelAction δ) μ` does.
  Unitarity is the same condition, the `K`-finite vectors are the compact-finite vectors, and a
  continuous matrix coefficient is square-integrable for the image measure exactly when its
  composite with `harrisClozelZeroEquiv n` is square-integrable for `μ`
  (`memLp_map_measure_iff`).

## The Harish-Chandra space and the derived action

Fix an irreducible unitary `δ`.

- `harishChandraSpace_clozelNoncompactZero δ hirr hunit`: the Harish-Chandra space of `δ` (smooth
  `K`-finite vectors) is the space of compact-finite vectors of
  `harrisMatrixCompactAction n Unit () (harrisClozelAction δ)`. The representation is admissible
  (`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`), so its `K`-finite vectors are
  smooth (`harishChandraSpace_eq_kFiniteVectors`), and the `K`-finite vectors are the
  compact-finite vectors by the previous section. `harrisClozelFiniteEquiv δ hirr hunit` is the
  resulting linear equivalence, the identity on vectors (`coe_harrisClozelFiniteEquiv`,
  `coe_harrisClozelFiniteEquiv_symm`).
- `hasDerivAt_harrisUnitaryExpCurve δ X hx`: for `X ∈ 𝔤` and a smooth vector `x`, the curve
  `t ↦ harrisClozelAction δ (harrisUnitaryExpCurve X _ t) x` has derivative
  `lieDerivativeFrechet X x` at `0`. The curve is `t ↦ δ(exp (t • X)) x`
  (`exp_smul_eq_harrisUnitaryExpCurve`), whose difference quotients converge to the Lie
  derivative by smoothness (`hasLieDerivativeFrechet_of_mem`).
  `hasDerivAt_harrisUnitaryExpCurve_of_mem hY hx` states the same for `Y` in the real form
  `harrisUnitaryRealForm n Unit ()`.
- `harrisClozelLie_eq_tmul_one hirr hunit hHC hdiff X x`: let `(ρ, dπ)` be a Harish-Chandra
  module of `δ` and `lie` a Lie action on the compact-finite vectors with
  `HasDerivAt (t ↦ harrisClozelAction δ (harrisUnitaryExpCurve Y hY t) x) (lie Y x) 0` for every
  `Y` in the real form (`hdiff`). Then `dπ (1 ⊗ X)` agrees with `lie X` for `X ∈ 𝔤`: both are the
  derivative at `0` of the same curve (the second clause of `IsHarishChandraModuleOf` and
  uniqueness of derivatives).
- `harrisClozelLie_eq_symm hirr hunit hHC hdiff z x`: under the same hypotheses,
  `dπ z` agrees with `lie ((harrisClozelLieEquiv n).symm z)` for every `z ∈ ℂ ⊗_ℝ 𝔤`, by
  induction on `z` from the previous item and `ℂ`-linearity of both sides.

## Harris matrix realizations from representations of `⁰G`

Fix an irreducible unitary `δ` with a Harish-Chandra module `(ρ, dπ)` (`hHC`).

- `isAdmissibleGKModule_harrisClozelAction hirr hunit`: the compact action
  `harrisMatrixCompactAction n Unit () (harrisClozelAction δ)` is admissible in the sense of
  `IsAdmissibleGKModule`. For a continuous finite-dimensional representation `τ` of
  `harrisUnitaryCompact n Unit ()`, the space of intertwiners is contained in the space of
  intertwiners of `τ ∘ (harrisClozelCompactEquiv n)⁻¹` for the maximal compact subgroup of
  `clozelNoncompactZero n`, which is finite-dimensional by admissibility of `δ`.
- `harrisClozelFiniteEquiv_compact hirr hunit hρ k x`: `harrisClozelFiniteEquiv` intertwines the
  compact action on the compact-finite vectors with `ρ ∘ harrisClozelCompactEquiv n`, given the
  first clause `hρ` of `IsHarishChandraModuleOf`.
- `harrisClozelLie hirr hunit dπ`: the Lie action of `HarrisUnitaryLieAlgebra n Unit` on the
  compact-finite vectors given by `Y ↦ e⁻¹ ∘ dπ (harrisClozelLieEquiv n Y) ∘ e` for
  `e = harrisClozelFiniteEquiv δ hirr hunit` (`coe_harrisClozelLie_apply`).
- `hasDerivAt_harrisClozelLie hirr hunit hHC Y hY x`: `harrisClozelLie` differentiates
  `harrisClozelAction δ` along the exponential curves: for `Y` in the real form,
  `harrisClozelLieEquiv n Y = 1 ⊗ Y` (`harrisClozelLieEquiv_of_mem`), and `dπ (1 ⊗ Y)` is the Lie
  derivative.
- `harrisClozelLie_eq hirr hunit hHC hdiff`: conversely, every Lie action `lie` satisfying
  `hdiff` as above equals `harrisClozelLie hirr hunit dπ`. So the Lie action of a Harris matrix
  realization is determined by its group action.
- `harrisClozelMatrixRepresentation hirr hunit hHC : HarrisMatrixRealRepresentation n Unit ()`:
  the Harris matrix realization with Hilbert space `δ.Space`, action `harrisClozelAction δ`
  (`harrisClozelMatrixRepresentation_action`) and Lie action `harrisClozelLie hirr hunit dπ`
  (`harrisClozelMatrixRepresentation_lie`). Irreducibility, admissibility and the derivative
  clause are the items above; the `(𝔤, K)`-module clause is `isGKModule_harrisClozel` applied to
  the third clause of `hHC`, transported along `harrisClozelFiniteEquiv` by
  `KottwitzReal.isGKModule_of_equiv`.
- `harrisClozelRepresentation_harrisClozelMatrixRepresentation_isEquivalent hirr hunit hHC`: the
  representation of the group of `clozelNoncompactZero n` carried by this realization is
  equivalent to `δ`, by the identity of `δ.Space`.
