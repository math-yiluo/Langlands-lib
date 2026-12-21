# The case (b) branch from the data at the derivative

Module `Langlands.Endoscopy.CoTempered.JacquetBranchB`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)", pp. 131–132.

In case (b) (`StarChain.CaseB`) the induction applies the derivative of order `m − 1` at
`(ρ₁, d)` and needs a lift of each output of that derivative to a smaller marked packet. In
the Library this requirement is the field `odd` of `StarBranchInputs`
(`Langlands.Endoscopy.CoTempered.StarBranches`): for a case `c`, a parabolic datum `P`, a Jacquet
table `T` and a swap `D`, if `c.X.D.π₀` is not almost supercuspidal with respect to `P`
(`¬ c.X.Almost P`), then for every chain
`C` in case (b) and every occurrence `τ` with `T.spectrum.prev C.ρ C.d D.occ = some τ` and
`TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`, the type `StarLiftB c C T D τ`
(`Langlands.Endoscopy.CoTempered.StarPacketB`) is inhabited. This module reduces that field
to data stated at `τ`, none of which is a smaller case of the induction. The reduction uses
`JacquetChoice.choose` (`Langlands.Endoscopy.CoTempered.JacquetChoice`) to construct the
smaller case and `JacquetChoice.liftB` (`Langlands.Endoscopy.CoTempered.JacquetChoiceB`) to
build the lift.

## Contents

- `JacquetInputsB c C T D τ` (structure): the data of case (b) at `τ`. Its fields are
  - a key `y`, a presentation `p` at `y` and a tempered target `Z : JacquetTarget p T.L` with
    `occ : Z.occ = τ`;
  - a rank change `A : JacquetRank c.T p`, a trace catalog `cat`, counts `N`, a source
    `Q : StarSource (A.inducing cat) S Z.inducing` and a cuspidal line `δ`;
  - the hypotheses of `JacquetChoice.choose` at `m := C.m − 1` and `n := 0`, apart from the
    retention of blocks and the positivity of `m`: `range`, `realization`, `inputs`, `line`,
    `recov` (a `JacquetRecovery` at the removal of `C.m − 1` short segments), `blocks` and
    `swapped`, with the types they have in `JacquetChoice.choose`;
  - `comp`: for every `P : JacquetChoice c C T Z A N Q δ (C.m − 1) 0`, if the type of the
    larger case is good, a same-type comparison `JacquetChoice.Comparison P D` exists;
  - the hypotheses of `JacquetChoice.liftB` about Weil representatives and the ordinary
    parameter: the bases `ρ` and `ρ'` with dimension functions `r₁` and `r₂`,
    `onLine : JacquetOrdinary.OnLine c δ C.ρ ρ`, `same` and `temp` on the retained segments
    `Q.m₀` and the tempered part `Q.φ`, and `shape`, `shape'` and `bases` (the initial-family
    shapes of `φ_{ψ₀}` on `ρ` and of `φ_{ψ₀'}` (from `A.ψ₀`) on `ρ'`, and simultaneous
    conjugacy of the Weil values of `ρ` and `ρ'` on the labels of
    `residualB c.X.φ₀ C.ρ C.d C.m`).
- `JacquetInputsB.lift`: from the statements `JacquetSelectStatement`,
  `JacquetTraceRowsStatement`, `JacquetTargetStatement`, `StarGoodBlocksStatement`,
  `JacquetMarksStatement`, `JacquetWordStatement`, `JacquetInsertionStatement`,
  `InitialWeilMatchStatement`, `DirectSumLStatement` and `JacquetOrdinaryStatement`, which this
  module does not prove, and from `H : JacquetInputsB c C T D τ`, `hb : C.CaseB`,
  `T.Previous` and `TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`, it proves
  `Nonempty (StarLiftB c C T D τ)`.

  Proof: the parameter equality and `H.occ` turn `JacquetBlocks.retainsB C hb` into the
  retention hypothesis `JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L Z.occ)` of
  `JacquetChoice.choose`, and `0 < C.m − 1` follows from `hb`. Then `JacquetChoice.choose`
  gives `P : JacquetChoice c C T Z A N Q δ (C.m − 1) 0`, `JacquetChoice.liftB` with `H.comp P`
  and the remaining fields of `H` gives `Nonempty (StarLiftB c C T D Z.occ)`, and `H.occ`
  rewrites `Z.occ` to `τ`.
- `JacquetInputsB.odd`: under the same ten statements, for a case `c`, a parabolic datum `P`,
  a table `T` with `T.Previous` and a swap `D`, if every `τ` allowed in the field `odd` of
  `StarBranchInputs` carries the data `JacquetInputsB c C T D τ`, then the conclusion of that
  field holds. It applies `JacquetInputsB.lift` at each such `τ`. With `R := L.ops G.extension`
  and `B := L.table G.extension`, its conclusion is the type of `StarBranchInputs.odd`, so it
  can be used as that field.
