# The adjoint action of a small exponential as a multiple of `ad Z`

Let `A` be a normed algebra over a field `F`. For `Z ∈ A`, `ad Z` is the commutator map
`Y ↦ ZY - YZ` (`adjointEndomorphism`).

## Algebra

`commutatorPowerSum Z Y k` is `c_k(Y) = ∑_{i < k} Z^i Y Z^(k-1-i)`. It satisfies:

- `mul_commutatorPowerSum_sub`: `Z c_k(Y) - c_k(Y) Z = Z^k Y - Y Z^k`, a telescoping sum;
- `commutatorPowerSum_commutator`: `c_k(ZY - YZ) = Z c_k(Y) - c_k(Y) Z`;
- `commutatorPowerSum_add` and `commutatorPowerSum_smul`: `c_k` is linear in `Y`.

## Norm estimates

`norm_pow_mul_le` and `norm_mul_pow_le` give `‖Z^i Y‖ ≤ ‖Z‖^i ‖Y‖` and
`‖Y Z^j‖ ≤ ‖Y‖ ‖Z‖^j` in any normed ring. For an ultrametric norm,
`norm_commutatorPowerSum_le` gives `‖c_k(Y)‖ ≤ ‖Z‖^(k-1) ‖Y‖`.

## The exponential

Now let `F` be a nontrivially normed ultrametric field of characteristic zero.

- `exists_pow_le_norm_factorial`: there is `r > 0` with `r^k ≤ ‖k!‖` for all `k`. If the
  residue characteristic is a prime `p`, take `r = ‖p‖`: then `‖k!‖ = ‖p‖^(v_p(k!))` and
  `v_p(k!) ≤ k`. If the residue characteristic is `0`, every `‖k!‖` equals `1`. This is the
  argument the Library uses for `exponentialPositiveRadius` in
  `Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart`, stated here as a public lemma.
- `exists_adjointEndomorphism_exp_factorization`: let `A` be a complete normed `F`-algebra
  with ultrametric norm. There are `ε > 0` and `c ∈ F`, `c ≠ 0`, with the following property.
  For every `Z` with `‖Z‖ < ε` there is an `F`-linear `Φ : A → A` that commutes with `ad Z`,
  satisfies `‖Φ Y‖ ≤ ‖c‖ ‖Y‖` for all `Y`, and has `ad(exp Z) = ad Z ∘ Φ`.
- `exists_norm_exp_le`: let `A` be a normed `F`-algebra with ultrametric norm, not
  necessarily complete. There is `ε > 0` such that for `‖Z‖ < ε` the point `Z` lies in the
  ball whose radius is the radius of the formal exponential series
  (`(NormedSpace.expSeries F A).radius`), and the value `NormedSpace.exp Z` satisfies
  `‖exp Z‖ ≤ max(‖1‖, 1)`. Here `NormedSpace.exp Z` is the `tsum` of the series. Inside that
  ball the norms of the terms are summable; the series itself converges in `A` when `A` is
  complete, which is the only case used in the module
  `Langlands.BaseChange.CompactCharacterBound.DiscriminantComparison`. Without completeness the
  series need not converge, and the bound is a statement about the `tsum` value.

## Proof of the factorization

Take `r` as above and `ρ > 0` below the radius of convergence of the exponential series
(`exponentialPositiveRadius`). Put `ε = min(r, ρ)` and choose `c` with `‖c‖ > r⁻¹`. Define
`Φ Y = ∑_{k ≥ 0} (k!)⁻¹ c_k(Y)` (the `k = 0` term is zero). Its `(k+1)`-st term has norm at
most `r⁻¹ ‖Y‖ (‖Z‖/r)^k`, so the series converges, and by the ultrametric inequality
`‖Φ Y‖ ≤ r⁻¹ ‖Y‖ ≤ ‖c‖ ‖Y‖`. Summing `mul_commutatorPowerSum_sub` termwise gives
`ad Z (Φ Y) = ∑ (k!)⁻¹ (Z^k Y - Y Z^k) = exp(Z) Y - Y exp(Z)`. Summing
`commutatorPowerSum_commutator` termwise gives `Φ ∘ ad Z = ad Z ∘ Φ`.

The bound on `‖exp Z‖` in `exists_norm_exp_le` is a termwise bound: every term `(k!)⁻¹ Z^k`
has norm at most `max(‖1‖, 1)`, and the ultrametric bound for `tsum`
(`IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg`) transfers it to the total sum
`NormedSpace.exp Z`. When `A` is complete this total sum is the limit of the partial sums.
