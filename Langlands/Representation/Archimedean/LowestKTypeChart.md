# The lowest `U(n)`-type vector along the rank-one chart

Module: `Langlands.Representation.Archimedean.LowestKTypeChart`, namespace
`Langlands.Archimedean.LowestKType`.

Notation as in `LowestKTypeIwasawa` and `LowestKTypeTransport`. For characters
`b : Fin n → ComplexCharacterData`, write `t_k = (b k).exponent` and `l_k = (b k).weight`. The
positions are `i` and `j` with `j = i + 1`, and `x̄(z) = 1 + z E_ji` is the lower unipotent
element (`Matrix.GeneralLinearGroup.transvection j i _ z`).

## Definitions

* `iwTorus i j z`: the diagonal units `ρ⁻¹` at `i`, `ρ` at `j`, `1` elsewhere.
* `iwUnipotent i j hj z`: `1 + z̄ E_ij` as an element of the upper unipotent subgroup
  `upperUnipotent n ℂ`.
* `kapUnitary i j hij z`: `κ(z)` as an element of `U(n)`.

## Results

* `lower_eq_iwasawa`: `x̄(z) = diagonalUnits (iwTorus i j z) · iwUnipotent i j hj z · κ(z)`
  in `GL_n(ℂ)` (from `transvection_eq_iwasawa`).
* `apply_lower_mul`: for `h` in a principal series `principalSeries ℂ n χ`,
  `h(x̄(z) k) = principalSeriesCharacter ℂ n χ (iwTorus i j z) · h(κ(z) k)`.
* `principalSeriesCharacter_iwTorus`: for the standard module of `List.ofFn b`, the character
  at `iwTorus i j z` is `exp(log ρ · ((2 t_j - 2 j) - (2 t_i - 2 i)))`.
* `minorWeight_mono`: `minorWeight c e` is non-decreasing.
* `lowestVector_lower_value`: let the weights of `b ∘ σ` be the minor weights of `(c, e)`, and
  let `f ∈ SF n (List.ofFn b)` satisfy `IsLowestVector (List.ofFn b) σ c e f`. Then
  `f(x̄(z) · P_{σ⁻¹} w₀) = M(w₀) · exp(log ρ · ((2 t_j - 2 j) - (2 t_i - 2 i) - |l_j - l_i|))`.

Since `log ρ = log(1 + |z|²)/2` and `j - i = 1`, the last value is
`M(w₀) (1 + |z|²)^β` with `β = -1 - (t_i - t_j) - |l_j - l_i|/2`.

## Proof of `lowestVector_lower_value`

By `apply_lower_mul`, the left side is the character value at `iwTorus i j z` (computed by
`principalSeriesCharacter_iwTorus`) times `f(κ(z) P_{σ⁻¹} w₀)`. Since `f` is a lowest vector,
`f(κ(z) P_{σ⁻¹} w₀) = M(P_σ κ_{i,j}(z) P_{σ⁻¹} w₀) = M(κ_{p,q}(z) w₀)`, with `p = σ⁻¹ i` and
`q = σ⁻¹ j` (`permMatrix_mul_kap_mul`). The weights there are `minorWeight c e p = l_i` and
`minorWeight c e q = l_j`.

* If `p < q`, then `l_i ≤ l_j` (`minorWeight_mono`) and `minorMonomial_kap_mul_wZero` gives
  `ρ^{l_i - l_j} M(w₀) = ρ^{-|l_j - l_i|} M(w₀)`.
* If `q < p`, `kap_swap` rewrites `κ_{p,q}(z) = κ_{q,p}(-z̄)` with `ρ(-z̄) = ρ(z)`. Then
  `l_j ≤ l_i` and the same lemma gives `ρ^{l_j - l_i} M(w₀) = ρ^{-|l_j - l_i|} M(w₀)`.

The powers of `ρ` are rewritten as exponentials (`zpow_rho_eq_exp`, `zpow_rho_inv_eq_exp`).

## Provenance

Derived. The computation evaluates the lowest `U(n)`-type vector on the lower unipotent
subgroup of the `SL_2(ℂ)` in the positions `i, j`, which is the input of the rank-one Jacquet
integral (module `LowestKTypeSwap`). No literature statement is claimed.
