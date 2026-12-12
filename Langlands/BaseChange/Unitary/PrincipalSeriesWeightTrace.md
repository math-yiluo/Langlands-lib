# Twisted traces on generalized weight spaces

Module: `Langlands.BaseChange.Unitary.PrincipalSeriesWeightTrace`.

Let `ρ` be a representation of a monoid `M` on a finite-dimensional complex vector space `E`
by commuting operators, let `θ` be an automorphism of `M`, and let `J` be an operator with
`J ∘ ρ(s) = ρ(θ s) ∘ J` and `J ^ d = 1` for some `d > 0`. This is the situation of the Jacquet
module of a representation with an action of the generator of a cyclic group acting on the
torus (Labesse, Duke Math. J. 61, 1990, Proposition 7′). The module computes
`trace (ρ(t) ∘ J)` from the generalized weight spaces of `ρ`: only the weights fixed by `θ`
contribute, each by its value at `t` times the trace of `J` on the weight space.

## Results

- `trace_mul_eq_mul_trace_of_twisted`: for a commuting family `T s = c s + (nilpotent)` with
  `J T s = T (θ s) J`, `c ∘ θ = c` and `J ^ d = 1`, `trace (T t ∘ J) = c t · trace J`. The
  operator `(T t - c t) ∘ J` is nilpotent: its `d`-th power is a product of commuting nilpotent
  operators `T (θ^i t) - c t` followed by `J ^ d = 1`.
- `trace_eq_sum_fixed_of_mapsTo`: for an internal direct sum `⨁ N i` and an operator mapping
  each `N i` into `N (σ i)`, the trace is the sum of the traces of its restrictions to the
  summands with `σ i = i`; the other summands contribute zero diagonal coefficients.
- `weightSpace ρ ψ = ⨅ s, maxGenEigenspace (ρ s) (ψ s)` is the simultaneous generalized weight
  space of weight `ψ : M → ℂ`. `mapsTo_weightSpace_of_commute` and
  `mapsTo_weightSpace_of_twisted` show that `ρ(t)` preserves it and that `J` maps it into
  `weightSpace ρ (ψ ∘ θ⁻¹)`; `isNilpotent_restrict_weightSpace` shows that `ρ(s) - ψ(s)` is
  nilpotent on it.
- `iSupIndep_weightSpace`, `iSup_weightSpace_eq_top`, `isInternal_weightSpace`: the weight
  spaces form an internal direct sum (simultaneous triangularization of commuting operators
  over `ℂ`, from Mathlib), indexed by any finite set `S` of weights containing those with
  nonzero weight space.
- `restrictTrace J W` is the trace of `J` on an invariant subspace `W` (zero if `W` is not
  invariant); `trace_restrict_weightSpace_of_fixed` evaluates the trace of `ρ(t) ∘ J` on a weight
  space whose weight is fixed by `θ`.
- `trace_mul_eq_sum_weightSpace`: `trace (ρ(t) ∘ J) = ∑ ψ(t) · restrictTrace J (weightSpace ρ ψ)`,
  the sum over the weights `ψ ∈ S` with `ψ ∘ θ = ψ`.

## Provenance

In Labesse's twisted trace formula (Duke Math. J. 61, 1990, Proposition 7′) the twisted trace on
the Jacquet module is computed weight by weight: the generator permutes the generalized weight
spaces of the torus, and a fixed weight space contributes the weight times the trace of the
generator. The statements and proofs here are the Library's linear algebra formulation.
