# Multiplier norms on relative similitude charts

The module `Langlands.BaseChange.Unitary.SimilitudeChartMultiplierNorms` proves three
statements about the multiplier groups of a relative similitude chart datum
`D : SimilitudeChartDatum F n` (`SimilitudeChartGroup`). The datum is a family of
unramified similitude data `D.relative i` over local fields `F i`, all base changes of one
cyclic unramified algebra `L` over `F₀` (`D.extension`, generator `σ`). The three
statements are the first three clauses of `ChartNormFibreComparison`. They concern only
multipliers: scalar norms, the multiplier images, and Hilbert's Theorem 90.

## Results

- `scalarNorm_scalarsₑ`: for `s : Lˣ`,
  `D.scalarNorm (D.scalarsₑ s) = D.scalars₀ (D.commonNorm s)`. The relative scalar norms of
  the common scalar `1 ⊗ s` are the images of the norm `N_{L/F₀}(s)`.
- `map_scalarNorm_Qₑ_le`: `(D.Qₑ c).map D.scalarNorm ≤ D.Q₀ c` for both chart constraints
  `c`. The scalar norms send chart multipliers of the extension groups to chart multipliers
  of the ordinary groups.
- `Bₑ_inf_ker_scalarNorm` (assuming `NeZero n`):
  `D.Bₑ ⊓ D.scalarNorm.ker = D.Bₑ.map D.coboundary`. The multipliers of the extension groups
  of scalar norm one are exactly the coboundaries `σ(b) / b` of such multipliers `b`.
- `mem_Bₑ_iff`, `mem_B₀_iff`: a family of multipliers lies in `D.Bₑ` (respectively `D.B₀`)
  if and only if each coordinate is a multiplier of the corresponding relative group.
- `scalarNorm_coboundary`: coboundaries have scalar norm one.

## Proofs

For `scalarNorm_scalarsₑ`, let `φ : L → L_i` be `s ↦ D.tensor i (1 ⊗ s)`. The relative
generator satisfies `σ_i^k(φ s) = φ(σ^k s)` (`D.tensor_generator`), and the relative degree
is the common degree (`D.degree_eq`). By `IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`,
applied to `L_i / F i` and to `L / F₀`, both norms are the cyclic product
`∏_k σ_i^k(φ s) = φ(∏_k σ^k s)`, viewed in `L_i`. The element
`1 ⊗ algebraMap F₀ L r` equals `algebraMap F₀ (F i) r ⊗ 1`, which `D.tensor_left` sends to
the image of `r` in `L_i`. The map `F i → L_i` is injective because `L_i` is a nonzero
product of fields.

For `map_scalarNorm_Qₑ_le`, the multiplier condition holds coordinatewise by
`scalarNorm_mem_range_multiplier`. For the constraint `one` the chart multiplier is `1`.
For `common` it is `D.scalarsₑ s`, whose norm is `D.scalars₀ (D.commonNorm s)` by the first
statement.

For `Bₑ_inf_ker_scalarNorm`, the inclusion `⊇` holds because `D.coboundary (D.νₑ x)` is the
multiplier of `D.action x / x` (`νₑ_action`), and the norm is invariant under the generator
(`Algebra.norm_eq_of_algEquiv`). The inclusion `⊆` holds coordinatewise by
`UnramifiedSimilitudeDatum.exists_range_multiplier_coboundary_eq`, which is Hilbert 90 for
the multipliers.
