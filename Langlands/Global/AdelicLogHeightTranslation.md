# Right translation of the logarithmic height on `[G]`

Module `Langlands.Global.AdelicLogHeightTranslation` proves that right translation by `g ∈ G(𝔸)`
changes the logarithmic height `σ_{[G]} = rationalLogHeight F G rho` of `[G] = G(F) \ G(𝔸)` by
at most `log max(1, ‖g‖)`, where `‖g‖ = RepresentationGrowth.adelicHeight F G rho g` is the
height of `g` for the matrix representation `rho`.

| Declaration | Content |
| --- | --- |
| `logHeightShift rho g` | `log max(1, ‖g‖)` (definition) |
| `logHeightShift_nonneg` | `0 ≤ log max(1, ‖g‖)` |
| `rationalLogHeight_mk_eq` | `σ_{[G]}(G(F) g) = 1 + log max(1, inf_{r ∈ G(F)} ‖r g‖₀)`, with `‖·‖₀ = adelicSourceNorm` |
| `bddBelow_adelicSourceNorm` | the family `r ↦ ‖r g‖₀` is bounded below |
| `rationalLogHeight_mk_mul_le` | `σ_{[G]}(G(F) x g) ≤ σ_{[G]}(G(F) x) + log max(1, ‖g‖)` |
| `rationalLogHeight_mk_le_mul` | `σ_{[G]}(G(F) x) ≤ σ_{[G]}(G(F) x g) + log max(1, ‖g⁻¹‖)` |

## Proofs

`rationalLogHeight` is defined in the Library through the representative `y.out` of a coset `y`.
`rationalLogHeight_mk_eq` removes the representative: `(G(F) g).out = q g` for some `q ∈ G(F)`
(`out_mk_eq_rational_mul`), and the infimum over `r ∈ G(F)` of `‖r q g‖₀` equals that of `‖r g‖₀`
after reindexing by right multiplication with `q`.

For `rationalLogHeight_mk_mul_le` with `N = 0` the source norm is constant (the matrix types are
subsingletons), so both heights agree and the shift is nonnegative. For `N > 0`, the Library's
submultiplicativity `RepresentationGrowth.adelicHeight_mul_le`, rewritten with
`adelicHeight_eq_scalar_mul_sourceNorm` and cancelled by the positive scalar, gives
`‖r x g‖₀ ≤ ‖r x‖₀ ‖g‖` for every `r`. Taking infima gives
`inf_r ‖r x g‖₀ ≤ (inf_r ‖r x‖₀) ‖g‖`, hence
`max(1, inf_r ‖r x g‖₀) ≤ max(1, inf_r ‖r x‖₀) · max(1, ‖g‖)`, and the logarithm turns the
product into the sum. The inverse estimate applies the first to `x g` and `g⁻¹`. The two bounds give
the absolute-change estimate since the group height is invariant under inversion
(`RepresentationGrowth.adelicHeight_inv`).

## Provenance

The estimate is the elementary translation property of heights on adelic quotients (compare the
weights of J. Bernstein, *On the support of Plancherel measure*, 1988, §3.1, where `w(g x) ≤
C(B, w) w(x)` for `g` in a ball `B`). It is derived here from the Library's submultiplicativity of
`adelicHeight`.
