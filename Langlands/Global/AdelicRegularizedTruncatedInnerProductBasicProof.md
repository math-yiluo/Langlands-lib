# Basic properties of Lapid's regularized truncated inner products: proof

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicProof`, namespace
`Langlands.Global`. It proves

- `regularizedTruncatedInnerProductBasic : RegularizedTruncatedInnerProductBasicStatement`,

the proposition in `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement`.
It supplies a threshold `c₀` for the canonical standard parabolic family, the compact-subgroup,
matrix-embedding and smoothness data of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`,
and a Haar measure on `G(𝔸)¹`.

For every standard parabolic `P`, every `T ∈ 𝔞_0` and every pair of automorphic forms `φ`, `ψ`
on `P(F) U_P(𝔸) \ G(𝔸)`, each continuation value of `I_P(φ, ψ, τ̂_P, T, ·)` equals
`regularizedTruncatedInnerProduct` at the same parameter, so the value is unique. The set of
parameters with a value is open in every complex linear coordinate system, and the regularized
value is holomorphic there. If the continuation has a value at some parameter and the twisted
integrals converge absolutely throughout a coordinate-open set, the integral at each point of
that set is the continuation value there.

If `c₀ < α(T)` for every simple relative root `α`, consider finite families of automorphic
forms `φ_a`, `ψ_b` on `P(F) U_P(𝔸) \ G(𝔸)`. If every pair `φ_a`, `ψ_b` has a continuation
value `v_{ab}` at the chosen parameter `ω₀`, then `∑_a c_a φ_a` and `∑_b d_b ψ_b` have
continuation value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`.

## Implemented proof

The theorem is the composition of two implications proved in other modules:

1. `ArthurTruncation.twistedTruncatedInnerProductCommonConvergence_of_rapidDecay`
   (module `Langlands.Global.AdelicTwistedPairingConvergence`):
   `RelativeTruncationRapidDecayStatement → TwistedTruncatedInnerProductCommonConvergenceStatement`.
   It is applied to `relativeTruncationRapidDecay`
   (module `Langlands.Global.AdelicRelativeTruncationRapidDecayProof`), the proof of the rapid
   decay of relatively truncated forms on Siegel sets. The result is the proposition
   `TwistedTruncatedInnerProductCommonConvergenceStatement` (module
   `Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement`): beyond a
   threshold `c₀`, for finitely many pairs of automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)`, the
   integrals defining all the `I_P(φ_a, ψ_b, τ̂_P, T, ω)` converge absolutely on one nonempty set
   of parameters `ω`, open in every complex linear coordinate system. The set is
   `{ω : Re ⟨ω, α^∨⟩ < −C for all α ∈ Δ_0}`, with `C` a common nonnegative upper bound for
   the finitely many termwise convergence bounds. Each `Q`-term uses the rapid decay of
   `Λ^{T,Q}` on Siegel sets of the Levi subgroup `M_Q`. On the relative split component
   `A_Q^G`, the cutoff `τ_Q^P τ̂_P` confines the support on the chart to a shifted orthant
   in the projected simple-coroot coordinates. The real part of `ω` gives exponential decay in
   those coordinates, with `C` chosen to absorb the growth bound and the modular density factor
   of the quotient measure.
2. `regularizedTruncatedInnerProductBasic_of_commonConvergence`
   (module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicReduction`):
   `TwistedTruncatedInnerProductCommonConvergenceStatement →
   RegularizedTruncatedInnerProductBasicStatement`, with the same threshold `c₀`. The first four
   clauses are properties of continuation values of exponentially twisted integrals (module
   `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation`, applied to `I_P` in
   `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic`) and do not use the
   hypothesis. The sesquilinearity clause compares the continuations of the pairs `φ_a`, `ψ_b`
   with that of the linear combinations on the common convergence set of step 1.

So the threshold `c₀` of the theorem is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
`Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`), which the convergence module
uses.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  §5.2, printed pp. 320–321, for the twisted integrals, their convergence and continuation,
  and the regularized values used in Lemma 5. Printed p. 318 gives the standing assumption
  that `T` is sufficiently regular. The proof of common convergence uses the chart estimate
  above.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, registered as `jacquet-lapid-rogawski-1999-periods`. Section 12, printed
  pp. 207–208, defines the regularized inner product (48) through regularized integrals on
  the split component. Lapid cites this construction in §5.2.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula, and
  Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12): §13,
  Proposition 13.2(a), printed p.71, the rapid decay of truncated forms, used for the Levi
  subgroups through `RelativeTruncationRapidDecayStatement`.
