# Transports of pinnings from pinned dual groups (statements)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealization`, namespace
`Langlands.Endoscopy.TransferFactor.Weil`. It contains two Prop-valued definitions and proves
neither of them:

```
Weil.RegularChoiceSplittingRealizationStatement : Prop
  -- Weil.ChoiceSplittingRealizationStatement, restricted to strongly regular γ_G

Weil.SplittingChangeTransportReductionStatement : Prop :=
  DeltaIIITwoChoiceTitsStatement →
    Cover.PinnedDualGroup.SplittingConjugacyStatement →
    Cover.PinnedDualGroup.SimpleTitsExistsStatement →
    Weil.RegularChoiceSplittingRealizationStatement →
    Weil.SplittingChangeTransportStatement
```

All five statements in the reduction are taken at the same universe `u`, including the three
universes of the two `Cover.PinnedDualGroup` statements.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2).

* (2.6.1): two Γ-splittings of `Ĝ` are conjugate by an element of `Ĝ`, and this element may be
  taken Γ-invariant. Langlands and Shelstad cite Kottwitz for this.
* (2.6.2): a change of the Borel subgroup containing `T` is given by a Weyl element `μ`.

`Weil.SplittingChangeTransportStatement` (module `TransferFactor.WeilSplittingTransport`) states
these two facts for the Γ-splittings of admissible choices, in the Library's matrix model. This
module isolates the inputs that statement needs.

## `Weil.RegularChoiceSplittingRealizationStatement`

Its binders and its conclusion are exactly those of `Weil.ChoiceSplittingRealizationStatement`
(module `TransferFactor.WeilChoiceSplittingRealization`). It adds one hypothesis,
`IsStronglyRegularPoint F K γG`, placed before `IsQuasiSplitChoice … γH γG c`. Fix quasi-split
data `hD : Weil.IsQuasiSplitTransferData …`, points `γH`, `γG` with `γG` strongly regular, and an
admissible choice `c`. The statement then gives:

* a pinned dual group `Dc` of `(c.rootDatum, c.base)` in `L.toMatrixLGroup`, for which `s₀` is a
  pinned Weil section (`Cover.IsPinnedWeilSection`). Its torus embedding is `c.dualTorus` and its
  simple root homomorphisms are `c.rootHom a` for `a ∈ c.base.support`;
* for every proof `hH` that the identity fibre of `D.group` is connected, a pinned dual group
  `DcH` of `(c.rootDatumH, c.baseH)` in the matrix L-group `⟨L.n, D.group, hH⟩`. For `DcH`, `sH`
  is a pinned Weil section, its torus embedding is `c.dualTorus` and its simple root
  homomorphisms are `c.rootHomH a`.

`Weil.ChoiceSplittingRealizationStatement` implies this statement: drop the extra hypothesis.

Strong regularity is assumed for two reasons:

* `Weil.SplittingChangeTransportStatement` assumes `IsStronglyRegularPoint F K γG`. The
  reduction therefore only needs the realization at strongly regular `γ_G`.
* `Weil.DeltaIIITwoChoicePinnedStatement` (module `TransferFactor.WeilCoherencePinned`) makes the
  same assumption. It provides the pinned data of the Γ-splittings of an admissible choice from
  which the pinned dual groups are built. A proof that goes through it reaches this restricted
  statement, but not `Weil.ChoiceSplittingRealizationStatement`.

## The four hypotheses of the reduction

* `DeltaIIITwoChoiceTitsStatement` (module `TransferFactor.WeilCoherenceTits`): for admissible
  choices, the root pairings are reduced, and the Γ-splittings have unique simple Tits elements
  satisfying the braid relations (`DualTits.SimpleLifts`) and rigid Tits representatives
  (`IsDualTitsRigid`). This holds on the side of `ᴸG` and on the side of `𝓗`. Only the first two
  clauses are used.
* `Cover.PinnedDualGroup.SplittingConjugacyStatement` (module `Cover.PinnedDualGroupChange`):
  take two pinned dual groups in the same matrix L-group, with a common pinned Weil section and
  torus embeddings that are conjugate up to the Weyl group. They are related by a transport whose
  conjugator commutes with the section. This is the conjugacy of (2.6.1).
* `Cover.PinnedDualGroup.SimpleTitsExistsStatement` (module `Cover.PinnedDualGroup`): the simple
  coroots of a pinned dual group have dual simple Tits elements. The reduction uses it to
  conjugate the embeddings `T̂ → Ĝ` of the two choices by an element of `Ĥ`. These two embeddings
  differ by a Weyl element of the pinning of `H`.
* `Weil.RegularChoiceSplittingRealizationStatement` (above): at strongly regular `γ_G`, the
  Γ-splittings of an admissible choice are the pinnings of pinned dual groups in the same matrix
  L-groups, with `s₀` and `sH` as pinned Weil sections.

The conclusion is the transport statement. It covers all fixed data satisfying
`Weil.IsQuasiSplitTransferData`, all strongly regular `γ_G` and all pairs of admissible choices
that differ only in `s_T`, the bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms.
