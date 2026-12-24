import Langlands.Endoscopy.TransferFactor.WeilCoherenceTits
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinned

/-! # The Tits facts at admissible choices from pinned dual groups, with a Weil-type group

For the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c` for `(γ_H, γ_G)`,
`Weil.DeltaIIITwoChoiceTitsStatement` (module `Langlands.Endoscopy.TransferFactor.WeilCoherenceTits`)
asserts, for the Γ-splittings carried by `c` on both sides, that the root pairing is reduced, that
`DualTits.SimpleLifts` holds and that the dual Tits representatives are rigid (`IsDualTitsRigid`).
This file states:

* `Weil.DeltaIIITwoChoiceTitsFromPinnedStatement`: the three statements on dual Tits elements of
  pinned dual groups (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`,
  `SimpleTitsUniqueStatement`, `BraidStatement`) and the realization of the splittings of
  admissible choices by pinned dual groups (`Weil.DeltaIIITwoChoicePinnedStatement`, module
  `Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`) give
  `Weil.DeltaIIITwoChoiceTitsStatement`.

The file states and proves nothing else.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.1, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`: the
existence, uniqueness and braid relations of the simple dual Tits elements of pinned dual groups,
and the realization of the splittings of admissible choices by pinned dual groups
(`DeltaIIITwoChoicePinnedStatement`), give the Tits facts at admissible choices on both sides
(`DeltaIIITwoChoiceTitsStatement`: reduced root pairing, `DualTits.SimpleLifts` and
`IsDualTitsRigid`). -/
def DeltaIIITwoChoiceTitsFromPinnedStatement : Prop :=
  Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
    Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, u} →
    Cover.PinnedDualGroup.BraidStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} → DeltaIIITwoChoiceTitsStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
