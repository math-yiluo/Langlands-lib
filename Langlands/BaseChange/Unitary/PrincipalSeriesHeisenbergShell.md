# The shell integral of a Heisenberg root group

This module, in the namespace `Langlands.BaseChange.Unitary.HeisenbergShell`, computes an
integral over `E × L` for two nonarchimedean local fields `E` and `L` whose residue
cardinalities satisfy `q_E = q_L²`, as for an unramified quadratic extension `E` of `L`. It is
the integral of Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, Compositio Math. 40 (1980), §3, for a multipliable root. The root group of the
quasi-split unitary group in three variables is a Heisenberg group with coordinates
`(x, t) ∈ E × L`. The spherical function at `s⁻¹ u` (`s` the simple reflection) depends only
on the level of `u` defined below. Casselman's Theorem 3.1 gives the factor
`c_α(χ) = (1 - q_{α/2}^{-1/2} q_α⁻¹ χ(a_α))(1 + q_{α/2}^{-1/2} χ(a_α))/(1 - χ(a_α)²)` for a
root `α` such that `α/2` is a root. Here `q_{α/2} = q_E = q_L²` and `q_α = q_L`, so with
`z = χ(a_α)` the factor is `(1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)`. The module proves only the
measure-theoretic part.
Identifying the integrand with the spherical function is not done here.

## Levels

* `level E L k` (for `k : ℕ`) is the set
  `S_k = {(x, t) : ord x ≥ -⌊k/2⌋, ord t ≥ -k}`, where `ord` is `FML.ord` (normalised
  valuation, `ord 0 = ⊤`). Equivalently `2 ord x ≥ -k` and `ord t ≥ -k`. `mem_level` unfolds
  membership.
* `level_mono`: the levels increase with `k`. `exists_mem_level`: every point lies in some
  level, using `exists_neg_le_ord` (every element has order at least `-N` for some `N`).
* `uniformizerUnit F` is the uniformizer `LocalField.uniformizer F` as a unit.
* `level_eq`: `S_k` is the product of the preimages of the valuation rings under
  `x ↦ ϖ_E^{⌊k/2⌋} x` and `t ↦ ϖ_L^k t`. `measurableSet_level` follows.
* `measure_level`: if the additive Haar measures `μ_E`, `μ_L` give the valuation rings
  volume one and `μ_L` is s-finite, then `(μ_E × μ_L)(S_k) = q_E^{⌊k/2⌋} q_L^k`. Here
  `q_F` is `residueUnit F` (`GeneralLinear.PositiveSpherical.residueUnit`), the residue
  cardinality as a positive real. The proof uses the scaling lemma
  `KazhdanPatterson.measure_preimage_pow_mul_integer`.

## The integral

`integral_eq`: suppose `μ_E`, `μ_L` are as above, `q_E = q_L²` (as natural numbers,
`LocalField.residueCardinality`), `|z| < 1`, and `Ψ : E × L → ℂ` satisfies `Ψ(p) = w^m`,
`w = q_L⁻² z`, whenever `p ∈ S_m` and `p ∉ S_k` for all `k < m`. Then `Ψ` is integrable for
`μ_E × μ_L`, and

`∫ Ψ d(μ_E × μ_L) = (1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)`.

The Lean proof follows the plan below.

1. Set `f_k = (w^k - w^{k+1}) 1_{S_k}`. For a point `p` let `m` be its least level
   (`Nat.find` on `exists_mem_level`). By `level_mono`, `f_k(p)` vanishes for `k < m` and
   equals `w^m (1 - w) w^{k-m}` for `k ≥ m`. The geometric series gives `Σ_k f_k(p) = w^m`,
   which is `Ψ(p)` (`hasSum_nat_add_iff'`, `hasSum_geometric_of_norm_lt_one`; here
   `|w| ≤ |z| < 1`).
2. By `measure_level` and `q_E = q_L²`, `μ(S_k) = q_L^{2⌊k/2⌋ + k}`. So
   `∫ f_k = q_L^{2⌊k/2⌋+k} (w^k - w^{k+1})`, and `∫ |f_k| ≤ |1 - w| |z|^k` because
   `2⌊k/2⌋ + k ≤ 2k` and `|w| q_L² = |z|`. These bounds are summable.
   `integral_tsum_of_summable_integral_norm` then exchanges integral and sum.
3. The terms split by parity of `k`. For `k = 2j` the term is `(1 - w) z^{2j}`, and for
   `k = 2j+1` it is `(1 - w) q_L⁻¹ z · z^{2j}` (`tsum_even_add_odd`). Summing the two
   geometric series in `z²` gives `(1 - w)(1 + q_L⁻¹ z)/(1 - z²)`.
4. This value is nonzero: `|w|`, `|q_L⁻¹ z|` and `|z²|` are all `< 1`. Integrability of `Ψ`
   therefore follows from `Integrable.of_integral_ne_zero`.

The term-by-term integration follows the proof of
`KazhdanPatterson.integral_eq_of_shell` (module `KPSphericalRankOne`), which treats the
one-variable case.
