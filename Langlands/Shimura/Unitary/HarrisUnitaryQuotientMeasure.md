# The measure of a square-integrable realization of the norm-one quotient

A square-integrable realization `L : HarrisUnitaryQuotientL2 n I d Δ` (module
`HarrisUnitaryMatsushimaSpectrum`) consists of a finite measure `L.measure` on `Q = Δ \ G¹`, a
unitary right action `L.rightAction` on `Lp ℂ 2 L.measure` with continuous orbits, and an
injective equivariant embedding `L.smoothEmbedding` of the smooth functions
`S∞ = harrisUnitarySmoothQuotient n I d Δ`. The structure does not require the measure to be a
Haar quotient measure. This module shows that it is one, up to a positive constant, whenever
`Δ` is discrete and `Q` is compact. It also shows that smooth functions are dense in
`L²(L.measure)`. Throughout, `G¹`, `Δ` and `Q` carry their Borel σ-algebras.

## Results

- `harrisUnitarySmoothBounded`, `mem_harrisUnitarySmoothBounded`: for compact `Q`, the bounded
  continuous functions `Q →ᵇ ℂ` whose underlying function lies in `S∞` form a star subalgebra.
- `harrisUnitarySmoothBounded_separatesPoints`: for discrete `Δ` its image in `C(Q, ℂ)`
  separates points (`exists_harrisUnitarySmoothQuotient_ne`).
- `integral_harrisUnitarySmoothQuotient_rightTranslate`: for every smooth `F` and `g ∈ G¹`,
  `∫ F(z g) dL.measure(z) = ∫ F(z) dL.measure(z)`. The integral of `F` is the inner product of
  the class of the constant function `1` with the class of `F`. The constant `1` is fixed by
  right translation, the embedding is equivariant and the action preserves inner products.
- `harrisUnitaryQuotientL2_measurePreserving`: for discrete `Δ` and compact `Q`, every right
  translation preserves `L.measure`. The image of `L.measure` under a right translation and
  `L.measure` itself are finite measures on a compact metrizable space. They give the same
  integral to every function of a point-separating star subalgebra containing the constants
  (previous item). Mathlib's
  `ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable`
  (Stone–Weierstrass uniqueness for finite measures) shows that they are equal.
- `harrisUnitaryQuotientL2_measure_ne_zero`: `L.measure ≠ 0`, since otherwise the injective
  embedding would identify the constant functions `1` and `0`.
- `exists_harrisUnitaryQuotientL2_isCompatible`: for discrete `Δ` and compact `Q` there is a
  constant `c > 0` such that `L.measure` is compatible (`IsCompatible`, Weil's integration
  formula) with `c • haar` on `G¹` and the counting measure on `Δ`. The Library's model
  `harrisUnitaryQuotientL2` has a measure compatible with `haar` and counting measure
  (`harrisUnitaryQuotientL2_isCompatible`). Two nonzero right-invariant regular measures on
  `Q` are proportional (`exists_pos_smul_eq_of_rightInvariant_quotient`), so
  `L.measure = c • ν₀` for that model measure `ν₀`. Each clause of `IsCompatible` scales
  linearly in the pair (ambient measure, quotient measure).
- `dense_range_harrisUnitaryQuotientL2_smoothEmbedding`: for discrete `Δ` and compact `Q`, the
  range of `L.smoothEmbedding` is dense in `Lp ℂ 2 L.measure`. By the Stone–Weierstrass theorem
  (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`) the smooth
  functions are dense in `C(Q, ℂ)`. The continuous functions have dense image in `L²`
  (`ContinuousMap.toLp_denseRange`; `L.measure` is a finite regular measure on a compact
  metrizable space). The class of a continuous smooth function under `ContinuousMap.toLp`
  equals its class under `L.smoothEmbedding`.

The identification of the realization's measure with the Haar quotient measure is what makes
the Weil formula, and with it the smoothing arguments of `HarrisUnitaryQuotientSmoothing`,
available for an arbitrary realization.
