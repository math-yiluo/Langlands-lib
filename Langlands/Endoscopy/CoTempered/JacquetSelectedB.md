# The case (b) branch from a selection with the target's duality

Module `Langlands.Endoscopy.CoTempered.JacquetSelectedB`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)", pp. 131–132.

In case (b) (`StarChain.CaseB`) the induction applies the derivative of order `m − 1` at
`(ρ₁, d)` and needs a lift of each output of that derivative to a smaller marked packet. In
the Library this requirement is the field `odd` of `StarBranchInputs`
(`Langlands.Endoscopy.CoTempered.StarBranches`): for a case `c`, a parabolic datum `P`, a Jacquet
table `T` and a swap `D`, if `c.X.D.π₀` is not almost supercuspidal with respect to `P`
(`¬ c.X.Almost P`), then for every chain `C` in case (b) and every occurrence `τ` with
`T.spectrum.prev C.ρ C.d D.occ = some τ` and
`TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`, the type `StarLiftB c C T D τ`
(`Langlands.Endoscopy.CoTempered.StarPacketB`) is inhabited.

The module `Langlands.Endoscopy.CoTempered.JacquetBranchB` reduces this field to the data
`JacquetInputsB`, whose comparison field quantifies over every
`JacquetChoice c C T Z A N Q δ (C.m − 1) 0`, whatever duality it carries on the smaller
packet. The present module reduces the same field to data whose comparison is required only for
the smaller
case constructed by `JacquetSelection.choice` (`Langlands.Endoscopy.CoTempered.JacquetSelection`)
from a selection `H : JacquetSelection c C T Z A N Q δ (C.m − 1) 0`. The duality of that case
and its index type are, by definition, those of the target `Z` (`JacquetSelection.choice_dual`,
`JacquetSelection.choice_I`). The smaller case comes from `JacquetSelection.select` and
`JacquetSelection.choice`, and the lift from `JacquetChoice.liftB`
(`Langlands.Endoscopy.CoTempered.JacquetChoiceB`). None of the data is a smaller case of the
induction.

## Contents

- `JacquetSelectedB c C T D τ` (structure): the data of case (b) at `τ`. Its fields are
  - a key `y`, a presentation `p` at `y` and a tempered target `Z : JacquetTarget p T.L` with
    `occ : Z.occ = τ`;
  - a rank change `A : JacquetRank c.T p`, a trace catalog `cat`, counts `N`, a source
    `Q : StarSource (A.inducing cat) S Z.inducing` and a cuspidal line `δ`;
  - the hypotheses of `JacquetSelection.select` at `m := C.m − 1` and `n := 0`, apart from the
    retention of blocks and the positivity of `m`: `range`, `realization`, `inputs`, `line`,
    `recov` (a `JacquetRecovery` at the removal of `C.m − 1` short segments), `blocks` and
    `swapped`, with the types they have in `JacquetSelection.select`;
  - `comp`: for every selection `H : JacquetSelection c C T Z A N Q δ (C.m − 1) 0` and every
    proof `good` of `StarGoodBlocksStatement`, if the type of the larger case is good, a
    same-type comparison `JacquetChoice.Comparison (H.choice good) D` exists;
  - the hypotheses of `JacquetChoice.liftB` about Weil representatives and the ordinary
    parameter: the bases `ρ` and `ρ'` with dimension functions `r₁` and `r₂`,
    `onLine : JacquetOrdinary.OnLine c δ C.ρ ρ`, `same` and `temp` on the retained segments
    `Q.m₀` and the tempered part `Q.φ`, and `shape`, `shape'` and `bases` (the initial-family
    shapes of `φ_{ψ₀}` on `ρ` and of `φ_{ψ₀'}` (from `A.ψ₀`) on `ρ'`, and simultaneous
    conjugacy of the Weil values of `ρ` and `ρ'` on the labels of
    `residualB c.X.φ₀ C.ρ C.d C.m`).

  Apart from `comp`, the fields are those of `JacquetInputsB`.
- `JacquetSelectedB.lift`: from the statements `JacquetSelectStatement`,
  `JacquetTraceRowsStatement`, `StarGoodBlocksStatement`, `JacquetMarksStatement`,
  `JacquetWordStatement`, `JacquetInsertionStatement`, `InitialWeilMatchStatement`,
  `DirectSumLStatement` and `JacquetOrdinaryStatement`, which this module does not prove, and
  from `H : JacquetSelectedB c C T D τ`, `hb : C.CaseB`, `T.Previous` and
  `TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`, it proves
  `Nonempty (StarLiftB c C T D τ)`. Unlike `JacquetInputsB.lift`, it does not use
  `JacquetTargetStatement`.

  Proof: the parameter equality and `H.occ` turn `JacquetBlocks.retainsB C hb` into the
  retention hypothesis `JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L Z.occ)` of
  `JacquetSelection.select`, and `0 < C.m − 1` follows from `hb`. Then
  `JacquetSelection.select` gives a selection `M : JacquetSelection c C T Z A N Q δ (C.m − 1) 0`,
  `JacquetChoice.liftB` applied to `M.choice good` with `H.comp M good` and the remaining
  fields of `H` gives `Nonempty (StarLiftB c C T D Z.occ)`, and `H.occ` rewrites `Z.occ` to `τ`.
- `JacquetSelectedB.odd`: under the same nine statements, for a case `c`, a parabolic datum
  `P`, a table `T` with `T.Previous` and a swap `D`, if every `τ` allowed in the field `odd` of
  `StarBranchInputs` carries the data `JacquetSelectedB c C T D τ`, then the conclusion of that
  field holds. It applies `JacquetSelectedB.lift` at each such `τ`. With `R := L.ops G.extension`
  and `B := L.table G.extension`, its conclusion is the type of `StarBranchInputs.odd`, so it
  can be used as that field.
