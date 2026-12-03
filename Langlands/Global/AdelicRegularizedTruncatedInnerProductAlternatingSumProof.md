# Lapid's Lemma 5 (1), the alternating sum of regularized inner products: proof

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumProof`, namespace
`Langlands.Global`. It proves

- `regularizedTruncatedInnerProductAlternatingSum :
  RegularizedTruncatedInnerProductAlternatingSumStatement`,

the unchanged proposition of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumStatement`, without
hypotheses: beyond a threshold `c₀` on the truncation parameter `T`, for automorphic forms `φ`,
`ψ` on `G(F) \ G(𝔸)` and every parameter `ω₀` at which all the
`I_P(φ_P, ψ_P, τ̂_P, T, ·)` have a value of their meromorphic continuation, the alternating sum
`∑_P (−1)^{dim 𝔞_P^G} I_P(φ_P, ψ_P, τ̂_P, T, ω₀)` of the regularized values over the standard
parabolic subgroups is `∫_{G(F) \ G(𝔸)¹} Λ^T φ · conj(Λ^T ψ)`.

## Implemented proof

The theorem applies
`ArthurTruncation.regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay`
(module `Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSum`),
`RelativeTruncationRapidDecayStatement → RegularizedTruncatedInnerProductAlternatingSumStatement`,
to `relativeTruncationRapidDecay` (module `Langlands.Global.AdelicRelativeTruncationRapidDecayProof`),
the proof of the rapid decay of relatively truncated forms on Siegel sets.

The implication follows Lapid's proof of Lemma 4. Its threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
`Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`). For `T` beyond it:

1. for `Re ⟨ω, α^∨⟩ < −C` for all simple roots `α` and a large `C`, all the integrals defining
   all the `I_P(φ_P, ψ_P, τ̂_P, T, ω)` converge absolutely
   (`exists_integrable_twistedPairingIntegrand`, module
   `Langlands.Global.AdelicTwistedPairingConvergence`);
2. on that cone the alternating sum is a double sum over pairs `Q ⊆ P` of integrals over
   `Q(F) \ G(𝔸)¹`; after interchanging the sums, Langlands' combinatorial lemma
   `∑_{P ⊇ Q} (−1)^{dim 𝔞_P^G} τ_Q^P τ̂_P = [Q = G]` (`ArthurRelative.sum_tau_mul_tauHat`, from the
   Library's `ArthurCombinatorics.tauTauHat_sum_eq_sigma` and `ArthurCombinatorics.sigma_self_eq_zero`)
   leaves the term `Q = P = G`, which is the integral of `Λ^T φ · conj(Λ^T ψ)` over
   `G(F) \ G(𝔸)¹` because `Λ^{T,G} = Λ^T` (`relativeTruncation_simpleFinset`, module
   `Langlands.Global.ArthurRelativeTruncationFull`) and `H_G = 0` on `G(𝔸)¹`;
3. both sides are values of meromorphic continuations that agree on the cone, and the right-hand
   side does not depend on `ω`, so the uniqueness of continuation values
   (`HasContinuationValue.unique`, module `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation`)
   gives the identity at every `ω₀` at which all the `I_P` have a value.

The Markdown page of `Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSum`
describes each step and the lemmas used.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  Lemma 5 (1), printed p.321, "proved exactly as Lemma 4 using (8), (9) and the fact that `Λ^T`
  is a projection"; Lemma 4 and its proof, printed p.319; the identities (8) and (9), printed
  p.317; the integrals `I_P`, §5.2, printed p.320. The Lean proof uses (9) and the proof of
  Lemma 4; it does not need (8) or the projection property, because both forms are truncated in
  each `Q`-term.
- J. Arthur, *A trace formula for reductive groups I*, Duke Math. J. 45 (1978), 911–952,
  registered as `arthur-1978-trace-formula-reductive-groups-I`: the remark after Corollary 6.2,
  printed p.940, the vanishing in (9) for `Q ≠ G`.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula, and
  Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12): §13,
  Proposition 13.2(a), printed p.71, the rapid decay of truncated forms, and the partial
  truncation `Λ^{T,P_1}`, printed p.73.
