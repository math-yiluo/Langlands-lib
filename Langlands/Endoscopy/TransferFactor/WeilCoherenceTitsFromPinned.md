# The Tits facts at admissible choices from pinned dual groups (Weil-type group)

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinned`. It states one
proposition in the namespace `Langlands.Endoscopy.TransferFactor.Weil` and does not prove it:
`DeltaIIITwoChoiceTitsFromPinnedStatement`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.1: for a based root datum with a splitting of the dual group, the Tits representatives `n(ω)`
of Weyl group elements are well defined (they do not depend on the reduced decomposition), after
Tits. Here the splittings are those that admissible choices carry (§2.6).

## Statement

`DeltaIIITwoChoiceTitsFromPinnedStatement` is the implication

    Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
      Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, u} →
      Cover.PinnedDualGroup.BraidStatement.{u, u, u} →
      DeltaIIITwoChoicePinnedStatement.{u} → DeltaIIITwoChoiceTitsStatement.{u}

with these parts:

- The three statements of the module `Langlands.Endoscopy.Cover.PinnedDualGroup`, taken at
  universe `u` in all parameters: for a pinned complex dual group `D : Cover.PinnedDualGroup P b
  L` realized in a matrix L-group, the simple dual Tits element of each simple root exists, is
  unique, and the simple dual Tits elements satisfy the braid relations.
- `DeltaIIITwoChoicePinnedStatement` (module
  `Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`): for data satisfying
  `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G` and admissible choices `c` for
  `(γ_H, γ_G)` (`IsQuasiSplitChoice`), the root pairing `c.rootDatum` is reduced and the
  Γ-splitting `(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group` is the splitting of a pinned
  dual group `Ĝ_c` realized in `L`. On the other side, `c.rootDatumH` is reduced, the fibre of
  `D.group` over `1` is connected, and `(c.baseH, c.dualTorus, c.rootHomH)` is the splitting of a
  pinned dual group `Ĥ_c` realized in `𝓗 = D.group`.
- The conclusion `DeltaIIITwoChoiceTitsStatement` (module
  `Langlands.Endoscopy.TransferFactor.WeilCoherenceTits`): with the same data, the same
  hypotheses and the same choices `c`, on both sides the root pairing is reduced,
  `DualTits.SimpleLifts` holds (each simple root has exactly one simple dual Tits element, and the
  simple dual Tits elements satisfy the braid relations), and `IsDualTitsRigid` holds (two dual
  Tits elements that act alike on `c.dualTorus(T̂)` by conjugation are equal).

The implication holds pointwise in the choices: the pinned realizations at given choices give the
Tits facts at those choices. The change-of-choices result `ChiChoiceChangeStatement` of LS §2.5
is not a hypothesis.

## Mathematical content

The three `Cover.PinnedDualGroup` statements give `DualTits.SimpleLifts` for the splitting of
any pinned dual group. By `DeltaIIITwoChoicePinnedStatement`, the splittings that the choices
carry are such splittings. Rigidity follows from `SimpleLifts`: each dual Tits element is the
Tits representative of its Weyl element, which acts on `c.dualTorus(T̂)` as that element. The
Weyl group acts faithfully on `T̂`, and `c.dualTorus` is injective because it is part of a dual
splitting (`IsDualSplitting`), which the `Δ_III₂` field of `IsQuasiSplitChoice` supplies.

With this implication, `DeltaIIITwoChoiceTitsStatement` reduces to the three Tits statements of
the module `Langlands.Endoscopy.Cover.PinnedDualGroup` and to `DeltaIIITwoChoicePinnedStatement`.
