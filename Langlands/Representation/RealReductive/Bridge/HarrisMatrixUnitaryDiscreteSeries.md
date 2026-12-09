# Harris matrix realizations as representations of `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryDiscreteSeries`,
namespace `Langlands.RealReductive`.

A Harris matrix realization `T : HarrisMatrixRealRepresentation n Unit ()` (module
`Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket`) is a continuous Hilbert action of the group
`HarrisUnitaryGroup n Unit ()`. This group is by definition the carrier
`(ClozelRealPlace.noncompactInvolution n).unitary` of the linear real reductive group
`clozelNoncompactUnitary n`, the unitary group `U(n - 1, 1)` of the module
`Langlands.Representation.RealReductive.Instances.Unitary`. The module compares the matrix
data of `T` with the corresponding real reductive data: the compact subgroup, the compact-finite
vectors, the group `⁰G`, irreducibility and the discrete-series property.

## Declarations

- `harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact n`: the compact subgroup
  `harrisUnitaryCompact n Unit ()` used by the matrix realizations equals
  `(clozelNoncompactUnitary n).maximalCompact`. Both are `harrisUnitaryK n Unit ()`, by
  `harrisUnitaryCompact_eq` and `clozelNoncompactUnitary_maximalCompact`.
- `clozelNoncompactUnitary_zeroGroup_eq_top n`: `⁰G` is the whole group. This is clause (d) of
  `generalLinearStructure n`. `mem_clozelNoncompactUnitary_zeroGroup n g` restates it for one
  element.
- `clozelNoncompactUnitaryZeroGroupEquiv n`: the isomorphism of topological groups from
  `U(n - 1, 1)` to its subgroup `⁰G`, `g ↦ g`. Its inverse is the inclusion.
  `coe_clozelNoncompactUnitaryZeroGroupEquiv` (simp) says the image of `g` has underlying
  element `g`.
- `harrisMatrixHilbertRepresentation T`: the `HilbertRepresentation` of `U(n - 1, 1)` with the
  Hilbert space `T.Space`, the action `T.action` and its joint continuity
  `T.continuous_action`. `harrisMatrixHilbertRepresentation_action` (simp) records the action.
  `harrisMatrixHilbertRepresentation_isIrreducible T` gives `IsIrreducible`, which is
  `T.irreducible`, since both are topological irreducibility of the same action.
- `mem_kFiniteVectors_clozelNoncompactUnitary_iff π v`: for a bounded representation `π` of
  `U(n - 1, 1)` on a complex inner product space, `v` is `K`-finite for
  `K = (clozelNoncompactUnitary n).maximalCompact` exactly when it is a finite vector of the
  compact action `harrisMatrixCompactAction n Unit () π`. After the subgroup equality above,
  both sides are the finite vectors of the restriction of `π` to the same subgroup.
- `isHarrisMatrixDiscreteSeries_iff_isDiscreteSeries T μ`: for every measure `μ` on
  `U(n - 1, 1)`, the matrix test `IsHarrisMatrixDiscreteSeries n Unit () T.action μ` holds
  exactly when `IsDiscreteSeries (clozelNoncompactUnitary n) (harrisMatrixHilbertRepresentation T)`
  holds for the image measure `μ.map (clozelNoncompactUnitaryZeroGroupEquiv n)` on `⁰G`.
- `isHaarMeasure_map_clozelNoncompactUnitaryZeroGroupEquiv μ`: the image of a Haar measure on
  `U(n - 1, 1)` is a Haar measure on `⁰G`.

## Proof of the discrete-series comparison

`IsDiscreteSeries R π μ'` (module `Langlands.Representation.RealReductive.Tempered`) is the
conjunction of unitarity on `⁰G` and the `L²(⁰G, μ')` property of the coefficients
`g ↦ ⟪v, π(g) w⟫` of `K`-finite vectors `v`, `w`. `IsHarrisMatrixDiscreteSeries` is the
conjunction of unitarity on the whole group and the `L²(μ)` property of the same coefficients
on the whole group, for the finite vectors of the matrix compact action.

- Unitarity: every element of `⁰G` is an element of the group, and every element `g` of the
  group is the element `clozelNoncompactUnitaryZeroGroupEquiv n g` of `⁰G`.
- Coefficients: a coefficient is continuous on `⁰G` (`continuous_coefficient`), hence
  almost everywhere strongly measurable, and the isomorphism is continuous, hence measurable
  for the Borel structures. Mathlib's `memLp_map_measure_iff` then shows that a coefficient lies
  in `L²` for the image measure exactly when its composite with the isomorphism lies in
  `L²(μ)`. That composite is the coefficient on the group. The two classes of vectors agree by
  `mem_kFiniteVectors_clozelNoncompactUnitary_iff`.

The Haar statement is Mathlib's instance `ContinuousMulEquiv.isHaarMeasure_map`.
