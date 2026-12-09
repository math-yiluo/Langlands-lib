# Proof of `CompactCentreTemperedStatement`

`Langlands.RealReductive.compactCentreTempered` proves `CompactCentreTemperedStatement`
(module `Langlands.Representation.RealReductive.CompactCentreTempered`): for a linear real
reductive group `R` of inner type with `R₀ = R.zeroReductive hR`, restriction
`π ↦ π.restrict R.zeroGroup` preserves and reflects unitarity on `⁰G`, temperedness and
discrete series, for measures `μ` on `⁰G` and `μ₀` on `R₀.zeroGroup` with
`μ₀.map Subtype.val = μ`.

The proof rests on three lemmas in the namespace
`Langlands.RealReductive.RealReductiveGroup`.

- `isUnitaryOnZeroGroup_restrict_iff`: `π|⁰G` is unitary on `R₀.zeroGroup` exactly when `π` is
  unitary on `⁰G`. An element of `R₀.zeroGroup` acts in `π|⁰G` as its image in `G` acts in `π`.
  Conversely every `g ∈ ⁰G` lies in `R₀.zeroGroup` by `mem_zeroGroup_zeroReductive`, the
  elementwise form of `⁰(⁰G) = ⁰G` (`zeroGroup_zeroReductive`, module
  `Langlands.Representation.RealReductive.ZeroReductiveProjection`).
- `mem_kFiniteVectors_restrict_iff`: a vector is `R₀.maximalCompact`-finite for `π|⁰G`
  exactly when it is `R.maximalCompact`-finite for `π`. By `mem_kFiniteVectors_iff`, both
  conditions say that the span of the translates `π(k) v` is finite dimensional, so it is
  enough that the two sets of translates are equal. They are, by
  `zeroReductive_maximalCompact` (`R₀.maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup`)
  and `maximalCompact_le_zeroGroup` (`R.maximalCompact ≤ R.zeroGroup`).
- `hasLpCoefficients_restrict_iff`: `π|⁰G` has `L^p(μ₀)` coefficients exactly when `π` has
  `L^p(μ₀.map Subtype.val)` coefficients. The `K`-finite vectors are the same, and the
  coefficient of `π|⁰G` on `R₀.zeroGroup` is the coefficient of `π` on `⁰G` composed with the
  inclusion `R₀.zeroGroup → ⁰G`. That inclusion is a measurable embedding
  (`measurableEmbedding_zeroGroup_val`), so `MeasurableEmbedding.memLp_map_measure_iff`
  gives the equivalence.

The theorem substitutes `μ = μ₀.map Subtype.val`. `IsTempered` and `IsDiscreteSeries` are
conjunctions of unitarity on `⁰G` with a condition on `L^p` coefficients, so the three lemmas
give the three equivalences.

Classically, square integrability of an irreducible unitary representation is taken modulo
the full centre (Borel–Wallach 2000, 0.2.8, printed p. 4; Wallach 1988, 1.8.2, printed
p. 39), and an irreducible admissible representation is tempered when its `K`-finite matrix
coefficients lie in `L^{2+ε}` for every `ε > 0` (Knapp 1986, §VII.11, property (1), printed
p. 198, and Theorem 8.53(a), printed p. 260; that theorem concerns irreducible admissible
representations). The Library's `IsDiscreteSeries` and `IsTempered` do not quotient by the
centre: they apply both coefficient tests, with exponent `2` and with every exponent `p > 2`,
to functions on `⁰G`, and they ask for unitarity on `⁰G`, for arbitrary Hilbert
representations. Because `⁰(⁰G) = ⁰G` with the same maximal compact subgroup, restricting
from `G` to `⁰G` changes none of these conditions; this is what the module proves.
