# The splitting step of LS Theorem 3.7.A from named inputs (proof, Weil-type data)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingChangeConditionalProof`. The theorem
`Weil.deltaZeroSplittingChangeConditional` proves
`Weil.DeltaZeroSplittingChangeConditionalStatement` of
`Langlands.Endoscopy.TransferFactor.WeilSplittingChangeConditional`: the five inputs named there
imply `Weil.DeltaZeroSplittingChangeStatement`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271: Theorem 3.7.A (p. 28) and the remark after its proof (p. 29); §3.1 for `s_T`; (2.6.1),
(2.6.2) (p. 19) and §3.5 for `Δ_III₂`.

## Proof

The theorem composes three proved reductions (modules in `Langlands.Endoscopy.TransferFactor`).

1. `Weil.splittingChangeTransportReduction` (`WeilSplittingTransportRealizationProof`) proves
   `Weil.SplittingChangeTransportStatement` from `Weil.DeltaIIITwoChoiceTitsStatement`,
   `Cover.PinnedDualGroup.SplittingConjugacyStatement`,
   `Cover.PinnedDualGroup.SimpleTitsExistsStatement` and `Weil.RegularChoiceSplittingRealizationStatement`.
   The simple Tits input is the theorem `Cover.PinnedDualGroup.simpleTitsExists`
   (`Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits`). The transport statement says that the
   old and the new Γ-splitting of an admissible choice carry twist data for one section and that an
   element `g` commuting with the section, with a Weyl element `ω`, carries the old pinning to the
   new one, for `ᴸG` and for `𝓗`.
2. `Weil.splittingChangeConjugatorOfTransport` (`WeilSplittingTransportReduction`) turns these
   transports into the conjugators of `Weil.SplittingChangeConjugatorStatement`: the element
   `h = g · n(ω) · j(u)` conjugates the old twisting into the new one, and the gauge change of the
   χ-data is the coboundary computed in `GaugeSignCoboundary` (LS (2.6.1) for `g`, (2.6.2) for
   `ω`).
3. `Weil.deltaZeroSplittingChangeReduction` (`WeilSplittingChangeReduction`) proves
   `Weil.DeltaZeroSplittingChangeStatement` from `Weil.DeltaIIITwoChoiceValueEqStatement`,
   `Weil.DeltaIIITwoChoiceCocycleClassStatement` and these conjugators.

## The five terms of `Δ_0`

The computation of each term is in `WeilSplittingChangeReduction` (see its Markdown page):

* `Δ_I` and `Δ_III₁`: they depend on the changed fields only through `s_T`, and `s_T` does not
  change (`Weil.sT_eq_of_isQuasiSplitChoice`, LS §3.1: `s_T` is the image of the central `s` under
  embeddings `T̂ → Ĝ` that differ on cocharacters by elements of the coroot span, and every
  preimage of `s` in `T̂` is trivial on the coroot span).
* `Δ_II` and `Δ_IV` do not involve the changed fields
  (`Weil.deltaZero_splittingChange_eq_of_deltaIIITwo_eq`).
* `Δ_III₂`: the conjugators of step 2 carry the χ-data embeddings `ξ_T`, `ξ_{T_H}` for the old
  Γ-splittings to χ-data embeddings for the new ones (LS (2.6.1), (2.6.2)); this changes the
  cocycle `a` of LS §3.5 by a coboundary (`Weil.deltaIIITwo_splittingChange_eq_of_conj`), and the
  value uniqueness and the cocycle property make the two values of `Δ_III₂` equal.

Where the Lean route departs from LS: LS take the conjugacy of Γ-splittings from Kottwitz and the
independence of the class of `a` as evident; here they are the inputs
`Cover.PinnedDualGroup.SplittingConjugacyStatement`, `Weil.RegularChoiceSplittingRealizationStatement`,
`Weil.DeltaIIITwoChoiceTitsStatement`, `Weil.DeltaIIITwoChoiceValueEqStatement` and
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, which this module assumes and does not prove.
