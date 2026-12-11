# Central points of the hyperspecial level with a prescribed multiplier

The module `Langlands.BaseChange.Unitary.SimilitudeLevelCenter` shows that every multiplier
of a point of the hyperspecial level `K` of a similitude model is the multiplier of a
central diagonal point of `K`, and uses this to restrict hyperspecial double cosets and the
Cartan decomposition from the product similitude groups of a `SimilitudeChartDatum` to its
multiplier charts `J₀ c = ν₀⁻¹(C₀ c)` and `Jₑ c = νₑ⁻¹(Cₑ c)`. These are the first four
clauses of `ChartSatakeComparison`.

The charts are the subgroups of similitudes with constrained multiplier of Kottwitz 1986
§4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285); in the Library their levels
`chartLevel₀`, `chartLevelₑ` are the intersections with the product levels. The Lean proofs
here are direct computations from the Library definitions.

## Abstract restriction lemmas

Let `ν : P →* A` be a homomorphism to a commutative group, `Cs ≤ A`, and `K, T ≤ P`.

- `ambientDoubleCosetRestricts_of_central`: if every `k ∈ K` has the multiplier
  `ν z = ν k` of some central `z ∈ K`, then `AmbientDoubleCosetRestricts (Cs.comap ν) K`
  holds: for `x` in `J = ν⁻¹(Cs)`, the points of `J` in `K x K` form the double coset of `x`
  for `K ∩ J`. If `y = a x b` with `a, b ∈ K` and `y ∈ J`, then `y = (a z) x (z⁻¹ b)` with
  `z⁻¹ b ∈ K ∩ J`, hence also `a z ∈ K ∩ J`.
- `exists_torus_doubleCoset_of_central`: if every point of `P` lies in `K t K` for some
  `t ∈ T`, and every multiplier of `K` is that of a central point of `K ∩ T`, then every
  `x ∈ ν⁻¹(Cs)` lies in `K t K` for some `t ∈ T ∩ ν⁻¹(Cs)`: from `x = a t b` take the central
  `z` with `ν z = ν (a b)` and write `x = (a z⁻¹) (z t) b`.

## Multipliers of the hyperspecial level

For a similitude model `C` over a commutative topological ring `S`:

- `valuation_eq_one_of_mul_eq_one`: in a valued field, if `a b = 1` and both have
  valuation at most one, then `a` has valuation one.
- `scalar_multiplier_eq_sum`: the coefficient of the multiplier `ν(g)` at an index `w` is
  the `(0, 0)` entry of `g g*` at `w`.
- `valuation_scalar_multiplier_le_one`: for an integral point `g` this coefficient has
  valuation at most one.
- `exists_unit_mul_fixedConj`: at an index `w` fixed by the conjugation, an element of
  valuation one fixed by the conjugation is `y · conj(y)` for a unit `y` of valuation one,
  by the norm criterion for the unramified quadratic extension
  (`exists_mul_conj_eq_iff_even_ord`).
- `exists_integral_norm`: if the scalar `t` has valuation one at every index, then
  `t = m · conj(m)` for a coefficient unit `m` of valuation one at every index (at a split
  pair `{w, bar w}` take `t` at the smaller index and one at the other).
- `scalarPoint t m hm` is the scalar similitude with coefficient `m` on the diagonal and
  multiplier `t`, for `m · conj(m) = t`; `multiplier_scalarPoint` and
  `matrixUnit_scalarPoint_apply` compute it.

From here on `S` is moreover a Hausdorff topological ring and `n ≠ 0`.

- `scalarPoint_commute`: scalar points are central; `scalarPoint_mem_T`: they are
  diagonal; `scalarPoint_mem_K`: they lie in `K` when `m` has valuation one at every index.
- `exists_central_of_valuation_eq_one`: every multiplier whose scalar has valuation one at
  every index is that of a central diagonal point of `K`.
- `valuation_scalar_multiplier_of_mem_K`: the multiplier of a point of `K` has valuation one
  at every index (apply `valuation_scalar_multiplier_le_one` to `k` and `k⁻¹`).
- `exists_central_of_mem_K`: every multiplier of `K` is that of a central diagonal point
  of `K`.
- `exists_mem_T_doubleCoset`: the Cartan decomposition `SimilitudeModel.cartan` stated as
  `g ∈ K t K` for some `t ∈ C.T`.

## The chart clauses

For a `SimilitudeChartDatum D` with `n ≠ 0` and a chart constraint `c`:

- `exists_central₀`, `exists_centralₑ`: every multiplier of the product level `K₀`
  (resp. `Kₑ`) is that of a central point of it in the image of the product torus,
  factor by factor from `exists_central_of_mem_K`.
- `exists_torus_doubleCoset₀`, `exists_torus_doubleCosetₑ`: the product Cartan
  decomposition through the image of the product torus.
- `ambientDoubleCosetRestricts₀`, `ambientDoubleCosetRestrictsₑ`: the clauses
  `AmbientDoubleCosetRestricts (D.J₀ c) D.K₀` and `AmbientDoubleCosetRestricts (D.Jₑ c) D.Kₑ`
  of `ChartSatakeComparison`.
- `exists_chartTorus_doubleCoset₀`, `exists_chartTorus_doubleCosetₑ`: every chart point lies
  in the product double coset `K (torusι t) K` of a torus point `t` whose image lies in the
  chart; these are the third and fourth clauses of `ChartSatakeComparison`.
