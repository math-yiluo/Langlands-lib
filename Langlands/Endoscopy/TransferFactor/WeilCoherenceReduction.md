# `Δ_III₂` at admissible choices from the coherence of the χ-data embeddings (Weil-type group)

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceReduction`. It states
`Langlands.Endoscopy.TransferFactor.Weil.DeltaIIITwoFromCoherenceStatement` and does not prove
it.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.6 and §3.5. By §2.6, the embeddings `ξ_T : ᴸT → ᴸG` and `ξ_{T_H} : ᴸT_H → ᴸH` attached to
χ-data and Γ-splittings are homomorphisms, determined up to conjugation by `T̂`. §3.5 defines
the cocycle `a` by `ξ ∘ ξ_{T_H} = a · ξ_T` and `Δ_III₂ = ⟨a, γ⟩`, and uses only these two facts
to see that `a` is a cocycle with a well-defined class.

## Statement

`Weil.DeltaIIITwoFromCoherenceStatement` is the implication

    Weil.DeltaIIITwoChoiceCoherenceStatement →
      Weil.DeltaIIITwoChoiceCocycleClassStatement ∧ Weil.DeltaIIITwoChoiceValueEqStatement

between three statements of the module `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`,
all at the same universe:

- `Weil.DeltaIIITwoChoiceCoherenceStatement`: at admissible choices `c` for a strongly regular
  `γ_G`, the χ-data embeddings into `ᴸG = L.group` (splitting `(c.base, c.rootHom, s₀)`) and
  into `ᴸH = D.group` (splitting `(c.baseH, c.rootHomH, sH)`) are coherent
  (`IsChiEmbeddingCoherent`): their matrix parts are multiplicative, and any two are conjugate
  by one element of `c.dualTorus(T̂)`.
- `Weil.DeltaIIITwoChoiceCocycleClassStatement`: at such choices, every function `a : W → T̂`
  satisfying `IsDeltaIIITwoCocycle` is a cocycle for the action `dualAct`, and any two such
  functions differ by a coboundary.
- `Weil.DeltaIIITwoChoiceValueEqStatement`: at such choices, every value `v` with
  `IsDeltaIIITwoValue` equals `deltaIIITwo` at these choices.

All three statements have the same fixed data and hypotheses: `Weil.IsQuasiSplitTransferData`,
a strongly regular `γ_G` (`IsStronglyRegularPoint`), and `IsQuasiSplitChoice` for
`(γ_H, γ_G)`. The implication therefore applies to the given choices only; it does not compare
different choices.

## Mathematical content

Let `c_G` and `c_H` be the matrix parts of χ-data embeddings on the two sides, and let
`c_H w = j (a w) · c_G w`. The matrix part `c_G w` conjugates `j(T̂)` as `w` acts on `T̂`, so
multiplicativity of `c_G` and `c_H` makes `a` a cocycle. If `c_G' = j h_G · c_G · (j h_G)⁻¹` and
`c_H' = j h_H · c_H · (j h_H)⁻¹`, the corresponding `a'` is `a` times the coboundary of
`h_H⁻¹ h_G`. Value uniqueness follows from the class: a value of `Δ_III₂`
(`IsDeltaIIITwoValue`) is `pair a γ` for some such `a`, and `IsTorusPairing` makes `pair`
multiplicative on cocycles and trivial on coboundaries, so `pair` takes the same value on
cocycles that differ by a coboundary.
