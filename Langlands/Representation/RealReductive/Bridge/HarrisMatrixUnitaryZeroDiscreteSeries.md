# Harris matrix realizations as discrete series of `⁰G` for `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryZeroDiscreteSeries`,
namespace `Langlands.RealReductive`.

Statements about discrete series of a connected inner-type group, such as the discrete-series
parameter predicate `IsDiscreteSeriesOfParameter` (module
`Langlands.Representation.RealReductive.DiscreteSeriesParameter`), are formulated for the linear
real reductive structure `R₀ = R.zeroReductive hR` on `⁰G` (module
`Langlands.Representation.RealReductive.ZeroReductive`). Their measures live on the split kernel
`⁰G` of `R₀` itself, and their representations are representations of `⁰G`. This module
supplies these data for `R = clozelNoncompactUnitary n`, the group `U(n - 1, 1)`, and a Harris
matrix realization `T : HarrisMatrixRealRepresentation n Unit ()`. Throughout,
`R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`.

## Declarations

- `RealReductiveGroup.zeroGroup_eq_top_of_zeroGroup_eq_top R hR S`: if `⁰G = G` for a linear
  real reductive group `R` on `G`, then every linear real reductive structure `S` on the group
  `⁰G` has `⁰(⁰G) = ⁰G`. The split kernel `zeroGroup` of a structure depends only on the
  topological group. It consists of the elements on which every continuous character to `ℝˣ`
  has square `1`. Since `⁰G` is all of `G`, a continuous character of `⁰G` is a continuous
  character of `G`.
- `clozelNoncompactUnitary_zeroReductive_zeroGroup_eq_top n`: the split kernel of `R₀` is all of
  `⁰G`. It is the previous statement with `clozelNoncompactUnitary_zeroGroup_eq_top`.
  `mem_clozelNoncompactUnitary_zeroReductive_zeroGroup n g` states it for one element.
- `harrisZeroGroupEquiv n`: the isomorphism of topological groups from `U(n - 1, 1)` to the split
  kernel of `R₀`, `g ↦ g`. Its inverse is the composite of the two subgroup inclusions.
  `coe_harrisZeroGroupEquiv` (simp) says that the image of `g` has underlying element `g`.
- `isHaarMeasure_map_harrisZeroGroupEquiv n μ`: the image of a Haar measure `μ` on
  `U(n - 1, 1)` is a Haar measure on the split kernel of `R₀` (for any Borel measurable
  structure on it).
- `harrisMatrixZeroRepresentation_isIrreducible T`: the representation
  `harrisMatrixZeroRepresentation T` of `⁰G` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule`) is
  irreducible. Since `⁰G` is all of `U(n - 1, 1)`, a closed subspace stable under `⁰G` is
  stable under the whole group, and `T.irreducible` applies.
- `isDiscreteSeries_harrisMatrixZeroRepresentation T μ hT`: if `T` passes the matrix
  discrete-series test `IsHarrisMatrixDiscreteSeries n Unit () T.action μ` for a measure `μ` on
  `U(n - 1, 1)`, then `harrisMatrixZeroRepresentation T` is a discrete series of `R₀`
  (`IsDiscreteSeries`) for the image measure `μ.map (harrisZeroGroupEquiv n)`. The two
  conditions of `IsDiscreteSeries` are as follows. Unitarity on the split kernel of `R₀` is
  unitarity of `T.action` at the underlying elements. For the `L²` condition, the `K`-finite
  vectors for the maximal compact subgroup of `R₀` are the finite vectors of the matrix compact
  action (`mem_kFiniteVectors_zeroReductive_iff`). The coefficient on the split kernel is
  continuous (`continuous_coefficient`), so it lies in `L²` of the image measure exactly when
  its composite with `harrisZeroGroupEquiv n` lies in `L²(μ)` (`memLp_map_measure_iff`). That
  composite is the matrix coefficient of the test.
