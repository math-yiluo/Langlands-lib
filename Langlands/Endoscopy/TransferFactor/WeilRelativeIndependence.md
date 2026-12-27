# Independence of `Δ_0` from the admissible choices (Weil data)

`Weil.deltaZeroIndependence` proves
`Langlands.Endoscopy.TransferFactor.Weil.DeltaZeroIndependenceStatement`
from `WeilRelativeStatements`. Fix data satisfying `Weil.IsQuasiSplitTransferData`,
a strongly regular `γ_G` and a point `γ_H`. The product
`Δ_0 = Δ_I · Δ_II · Δ_III₁ · Δ_III₂ · Δ_IV` takes the same value at any two admissible
choices for `(γ_H, γ_G)`. This is Langlands–Shelstad, *On the definition of transfer
factors* (1987), Theorem 3.7.A and the remark after the proof (pp. 28–29), for
quasi-split `G` over a nonarchimedean local field.

## Route

Given admissible choices `c` and `c'`, `Weil.deltaZeroIndependenceReduction`
in `WeilRelativeStepsReduction` constructs admissible intermediate choices
`c₀, c₁, c₂` and composes four equalities. The steps below follow their order
in the equality from `c` to `c'`.

1. **Admissible embedding** (`Weil.DeltaZeroTransportStatement`). Transport the
   a-data, χ-data, Borel subgroups, `s_T` and dual splittings of `c` to the
   embedding data `T_H → T` of `c'` to obtain `c₀`.
   The new splitting invariant equals the transported old one times the ratio of
   the new and transported conjugacy classes in torus cohomology (Lemma 3.2.B).
   Pairing that ratio with `s_T` gives inverse changes in `Δ_I` and `Δ_III₁`
   (Lemma 3.4.A). Lean proves their product unchanged in a single transport
   argument. The root bijection preserves `Δ_II` by Lemma 3.3.B and `Δ_IV` by
   §3.6. The transported χ-data embeddings preserve `Δ_III₂` by the remark
   before Lemma 3.5.A.

   The Lean proof `Weil.deltaZeroTransportReduction` in `WeilTransportReduction`
   uses the following results.
   - the strong-regularity facts `Weil.choiceCentralizerLeTorus` and
     `Weil.endoscopicCentralizerLeTorus`
   - the transport of Δ_I·Δ_III₁ products, `Weil.deltaIDeltaIIIOneTransport`, used through
     `Weil.deltaZeroAlongTransportReduction`
   - the transport of tori, `Weil.DeltaZeroTorusTransportStatement`. It follows
     (`Weil.deltaZeroTorusTransportReduction`) from the correspondence of roots under
     `ℓ : X_*(T_H) → X_*(T)` (`Weil.endoscopicRootCorrespondence`, LS §1.2–§1.3).

2. **a-data** (`Weil.DeltaZeroADataChangeStatement`). Replace the a-data in `c₀`
   by those of `c'` to obtain `c₁`. `exists_isDeltaIValue` supplies its Δ_I
   witness. If the a-data change by
   `a'_α = a_α b_α`, `Δ_I` is multiplied by `∏ χ_α(b_α)` over the symmetric orbits outside
   `H` (Lemma 3.2.C, whose proof computes each factor by Lemma 3.2.D), and `Δ_II` by the
   inverse, `∏ χ_α(b_α)⁻¹` (Lemma 3.3.C). The product is unchanged. The proofs are `Weil.deltaZeroADataChangeReduction`,
   `Weil.deltaIADataChangeFromValue` and, for the values of `Δ_I`,
   `Weil.deltaIValueADataChange`.
3. **χ-data** (`Weil.DeltaZeroChiDataChangeStatement`). Replace the χ-data
   and Weil χ-data of `c₁` by those of `c'` to obtain `c₂`. The new cochains
   for `G` and `H` give a new cocycle witnessing admissibility. Grouping
   roots outside `H` into pairs of opposite Galois orbits gives the multiplier
   for `Δ_II` in Lemma 3.3.D. Its inverse multiplies `Δ_III₂` by Lemma 3.5.A.
   If a root argument outside `H` vanishes, both `Δ_II` terms are zero. The proof is
   `Weil.deltaZeroChiDataChangeReduction`.

4. **Borel subgroups and Γ-splittings** (`Weil.DeltaZeroSplittingChangeStatement`).
   Only `s_T`, the root data with their bases, the dual torus embedding and the
   root homomorphisms can differ between `c₂` and `c'`. Reindexing identifies
   the root data, leaving the changes of bases (Borels) and splittings.
   `Weil.sT_eq_of_isQuasiSplitChoice` proves that `s_T` is unchanged because
   the two transports through `H` differ on cocharacters by elements of the
   coroot span, on which the endoscopic element is trivial (LS §3.1).
   This fixes `Δ_I` and `Δ_III₁`. Neither `Δ_II` nor `Δ_IV` uses these fields.
   The conjugators in LS (2.6.1)–(2.6.2) carry the two χ-data embeddings to
   the new splittings. Their discrepancy changes the §3.5 cocycle by
   `w ↦ (w·t)t⁻¹` for a dual torus element `t`, so its pairing is unchanged.
   This proves the last equality (`Weil.deltaZeroSplittingChangeReduction`). The
   conjugator (`Weil.SplittingChangeConjugatorStatement`) comes from the transport of
   splittings (`Weil.splittingChangeConjugatorOfTransport`). That transport
   (`Weil.splittingChangeTransportReduction`, a proof of
   `Weil.SplittingChangeTransportReductionStatement`) uses the following inputs.
   - the dual Tits elements of the admissible choices (`Weil.deltaIIITwoChoiceTitsFromPinned`)
   - the conjugacy of pinnings stable under the Weil action
     (`Cover.PinnedDualGroup.splittingConjugacy`, a proof of
     `Cover.PinnedDualGroup.SplittingConjugacyStatement`)
   - the existence of simple Tits elements (`Cover.PinnedDualGroup.simpleTitsExists`)
   - the realization of the splittings of strongly regular choices
     (`Weil.RegularChoiceSplittingRealizationStatement`). It follows
     (`Weil.choiceSplittingRealizationFromPinned`) from the pinned realization of
     admissible choices (`Weil.DeltaIIITwoChoicePinnedStatement`, below) and from the fact that a
     conjugation of a pinned dual group that preserves its splitting is a pinned automorphism
     (`Cover.PinnedDualGroup.pinnedConjugation`, LS §2.6).

## Uniqueness for a fixed admissible choice

`Weil.deltaIChoiceValueEq` in `WeilDeltaIComparison` compares the splitting classes
by LS (2.3) and Lemma 2.3.A and hence the values of `Δ_I` by §3.2.
`deltaIIIOneValueEq` gives the uniqueness needed for `Δ_III₁` during transport.
For **each fixed choice** the value of `Δ_III₂` is unique
(`Weil.DeltaIIITwoChoiceValueEqStatement`), and the functions `a` satisfying the
§3.5 construction are cocycles in a single cohomology class
(`Weil.DeltaIIITwoChoiceCocycleClassStatement`).
The last two follow from the coherence of the χ-data embeddings
(`Weil.deltaIIITwoFromCoherence`). That coherence comes from the pinned realization of the
splittings (`Weil.deltaIIITwoChoiceCoherenceFromPinned`), which uses the following facts.
- the change by a coboundary of the §2.5 cochain under changes of auxiliary
  representatives for fixed χ-data (`ChiChoiceChange.chiChoiceChange`)
- the existence, uniqueness and braid relations of the dual simple Tits elements of a
  pinned dual group (`Cover.PinnedDualGroup.simpleTitsExists`,
  `Cover.PinnedDualGroup.simpleTitsUnique`, `Cover.PinnedDualGroup.braid`)
- the pinned realization of admissible choices (`Weil.DeltaIIITwoChoicePinnedStatement`).
  It follows (`Weil.deltaIIITwoChoicePinnedFromRepin`) from re-pinning a pinned
  dual group (`Cover.PinnedDualGroup.repin`, a proof of
  `Cover.PinnedDualGroup.RepinStatement`) and from the identification of the
  root data of the choices with those of the pinnings
  (`Weil.deltaIIITwoChoiceRootDatum`, a proof of
  `Weil.DeltaIIITwoChoiceRootDatumStatement`, LS §1.3).

The proof uses `propext`, `Classical.choice` and `Quot.sound`.
