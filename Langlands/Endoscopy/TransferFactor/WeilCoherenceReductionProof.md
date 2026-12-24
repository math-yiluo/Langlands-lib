# Proof that coherence of the χ-data embeddings gives the class and value of `Δ_III₂`

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceReductionProof`. It proves
`Weil.DeltaIIITwoFromCoherenceStatement` of
`Langlands.Endoscopy.TransferFactor.WeilCoherenceReduction`; the theorem is
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoFromCoherence`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§3.5: the cocycle `a` with `ξ ∘ ξ_{T_H} = a · ξ_T` is a cocycle, its class does not depend on
the choice of `ξ_T` and `ξ_{T_H}` within their `T̂`-conjugacy classes, and
`Δ_III₂ = ⟨a, γ⟩` is well defined. The Lean proof follows this argument.

## General lemmas

In the namespace `Langlands.Endoscopy.TransferFactor`, for an arbitrary matrix model
`L : TwistedMatrixLGroup W`, an endoscopic datum `D`, root pairings `P`, `PH` with bases, Galois
actions `ρX`, `ρY`, χ-data `χ`, a dual torus `j` and splittings `(x, s₀)`, `(xH, sH)`:

* `isDualCocycle_of_coherent`: if `IsChiEmbeddingCoherent` holds on both sides, every `a` with
  `IsDeltaIIITwoCocycle` is a cocycle (`IsDualCocycle`). From `c_H = j(a) c_G`,
  `j(a(ww')) = c_H(ww') c_G(ww')⁻¹`; multiplicativity of `c_H` and `c_G` (first conjunct of
  coherence) rewrites this as `j(a(w)) · c_G(w) j(a(w')) c_G(w)⁻¹`, and
  `IsChiEmbedding.conj_torus` (module `Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`)
  gives `c_G(w) j(t) c_G(w)⁻¹ = j(w t)`. Injectivity of `j` (`IsDualSplitting.injective`)
  concludes.
* `exists_coboundary_of_coherent`: for two such functions `a₁`, `a₂` with embeddings
  `c_G₁, c_H₁` and `c_G₂, c_H₂`, the second conjunct of coherence gives `h_G`, `h_H` with
  `c_G₂ = j(h_G) c_G₁ j(h_G)⁻¹` and `c_H₂ = j(h_H) c_H₁ j(h_H)⁻¹`; then
  `a₂(w) = a₁(w) · (w t) t⁻¹` for `t = h_H⁻¹ h_G`, by the same conjugation formula and
  commutativity of `T̂`.
* `isDeltaIIITwoValue_unique`: if every `Δ_III₂` function is a cocycle and any two differ by a
  coboundary, two values `v₁`, `v₂` of `IsDeltaIIITwoValue` agree: writing `a₂ = a₁ · ∂t`, the
  fields `map_mul` and `coboundary` of `IsTorusPairing`, with `isDualCocycle_coboundary`
  (module `SplittingChangeReduction`), give `pair a₂ γ = pair a₁ γ`.
* `deltaIIITwo_eq_of_cocycleClass`: under the same hypotheses `deltaIIITwo` equals every value,
  by `isDeltaIIITwoValue_deltaIIITwo` (module
  `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`).

## Proof of `Weil.deltaIIITwoFromCoherence`

Given `Weil.DeltaIIITwoChoiceCoherenceStatement`, fix the data, the points and the admissible
choices `c` of either target statement. The coherence statement gives coherence on both sides
for the data of `c`. The first two general lemmas give
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, and with them `deltaIIITwo_eq_of_cocycleClass`
gives `Weil.DeltaIIITwoChoiceValueEqStatement`.

## Checks

The module compiles with no errors or warnings; `Weil.deltaIIITwoFromCoherence` depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.
