# Eigenvalues of matrices with weighted valuation bounds

The module `Langlands.LinearAlgebra.WeightedValuationEigenvalue` proves an elementary
ultrametric bound for eigenvalues, and the extension of a valuation bound for an additive
map from a generating family to the whole group.

## Statement

`Langlands.WeightedValuationEigenvalue.le_eigenvalue`: let `K` be a field with an additive
valuation `ω : AddValuation K (WithTop ℝ)`, let `n` be a finite index type, `A` an
`n × n` matrix over `K`, `w : n → ℝ` a weight on the indices and `d : ℝ`. Suppose
every entry satisfies

  `ω (A c c') ≥ d + w c' - w c`  for all `c, c'`.

If `u ≠ 0` and `A u = μ u`, then `ω μ ≥ d`.

A typical matrix satisfying the hypothesis is `diag(x_c) + Σ_a y_a E_a`, where every
`ω (x_c) ≥ d`, each `E_a` has entries of nonnegative valuation supported on the pairs
`(c, c')` with `w c = w c' + α_a`, and `ω (y_a) ≥ d - α_a`: each entry is then a sum of
terms of valuation at least `d + w c' - w c`.

## Proof

The proof is the usual weighted-norm argument. Put `f c = ω (u c) + w c` in `WithTop ℝ` and
choose `c₀` at which `f` is least (`Finset.exists_min_image`). Since some coordinate of `u`
is nonzero, `f` takes a finite value there, so `f c₀` and `ω (u c₀) = r` are finite.

For every `c'`, the hypothesis on `A` and the minimality of `c₀` give

  `ω (A c₀ c' * u c') = ω (A c₀ c') + ω (u c') ≥ (d - w c₀) + f c' ≥ (d - w c₀) + f c₀ = d + r`.

The ultrametric inequality for finite sums (`AddValuation.map_le_sum`) gives
`ω ((A u) c₀) ≥ d + r`. The left side is `ω (μ * u c₀) = ω μ + r`, and cancelling the
finite value `r` (`WithTop.add_le_add_iff_right`) gives `ω μ ≥ d`.

## Bounds on a generating family

`Langlands.WeightedValuationEigenvalue.le_of_span`: let `ω : AddValuation K (WithTop ℝ)` on a
field `K`, let `f : M →ₗ[ℤ] K` be an additive map from an abelian group `M`, and let
`e : ι → M` be a family whose `ℤ`-span is all of `M`. If `d ≤ ω (f (e i))` for every `i`
(with `d : WithTop ℝ`), then `d ≤ ω (f m)` for every `m : M`.

Proof: the set of `m` with `d ≤ ω (f m)` is an additive subgroup of `M`. It contains `0`,
since `ω 0 = ⊤`; it is closed under addition, since `ω (x + y) ≥ min (ω x) (ω y)`; and it is
closed under negation, since `ω (-x) = ω x`. As a `ℤ`-submodule
(`AddSubgroup.toIntSubmodule`) it contains every `e i`, hence their span, which is `M`.
