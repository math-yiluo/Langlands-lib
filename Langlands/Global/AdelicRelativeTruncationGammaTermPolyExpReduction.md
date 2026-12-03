# The `Γ'` terms of a truncated Levi pairing are polynomial exponential, given integrability

Module `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpReduction`.

## Quotient measures

`LeftCosetSpace.discreteQuotientMeasure_smul`: for a discrete subgroup `Γ` of a second countable
topological group `H` and `c ≥ 0`, the quotient of `c ν` is `c` times the quotient of `ν`. The
quotient measure is the image of the restriction to a fundamental domain, and restriction and image
are linear in the measure.

## The reduction

`relativeTruncationGammaTermPolyExp_of_integrable : RelativeTruncationGammaTermIntegrableStatement →
RelativeTruncationGammaTermPolyExpStatement`.

**If the unfolded Levi integrand of every term of Arthur's `Γ'` expansion is integrable, then the Levi
pairings of these terms are polynomial exponential.** The conclusion concerns the folded
pairing in `RelativeTruncationGammaTermPolyExpStatement`. The proof adapts the trace-kernel
unfolding of Arthur 1981, *The trace formula in invariant form*, §2, pp. 16–17, and uses the
weighted cone integral based on Lemma 2.2, pp. 15–16. It supplies the contributions to the
proof of Lapid 2011, formula (11), p. 321.

The threshold `c₀` is the one of the integrability statement. For bounds `b` and `n` the budget is
`l = 2^{|Δ_0|} b² (b² 2^{|Δ_0|} (2n + 1) + 1)`.

Fix `R ⊆ Q`, a Haar measure `μ_M` on `M_Q(𝔸)¹`, automorphic forms `φ`, `ψ ∈ 𝒜_Q` with the given expansions
of `φ_R` and `ψ_R`, `g ∈ G(𝔸)` and `T_1` beyond `c₀`. The proof has three steps.

1. **Haar measure.** `μ_M` is `s` times the canonical Haar measure, with `s > 0`
   (`isMulLeftInvariant_eq_smul`, `haarScalarFactor_pos_of_isHaarMeasure`). By
   `discreteQuotientMeasure_smul`, the quotient of `μ_M` on `Λ_R \ M_Q(𝔸)¹` is `s` times
   `haarQuotientMeasure`. The integrability statement therefore gives integrability for
   `haarQuotientMeasure`.
2. **Polynomial exponential.** `leviIntegral_mem_polyExpSpace` puts the unfolded integral, as a function
   of `X`, in a finite-dimensional space of polynomial exponential functions with the exponents
   `relativeGammaTermExponent`. Then `isPolyExpWithin_of_mem_polyExpSpace` gives a function
   `P ∈ PE_{≤ l}(A)`, the integral times `s`. The bound uses at most `2^{|SQ|} k k' ≤ 2^{|Δ_0|} b²`
   exponents, each with degree at most `k k' 2^{|SQ ∖ SR|} (2n + 1)`.
3. **Unfolding.** For each `X`, `integral_relativeCosets_unfold` (module
   `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`) turns the pairing on
   `M_Q(F) \ M_Q(𝔸)¹` of the sum over `R(F) \ Q(F)` into the unfolded integral on
   `Λ_R \ M_Q(𝔸)¹` for the quotient of `μ_M`. It gives both integrability and equality of the
   integrals. The latter integral is `s` times the integral for `haarQuotientMeasure`, that is, `P(X)`.

The continuity and the invariance of `φ` and `ψ` come from the definition of `IsAutomorphicOn`.
