# The case (b) branch from a selection with one Weil-label model

Module `Langlands.Endoscopy.CoTempered.JacquetModelB`.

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

The module `Langlands.Endoscopy.CoTempered.JacquetSelectedB` reduces this field to the data
`JacquetSelectedB`, which contain two families of Weil representations `ρ`, `ρ'` on the Weil
labels, the Arthur shapes of the original parameter in `ρ` and of the smaller parameter
`residualB c.X.φ₀ C.ρ C.d C.m` in `ρ'`, and a simultaneous conjugacy of their Weil values. The
present module replaces these five fields by one family `ρ`, trivial on `SL₂`, whose Weil traces
on the labels of the original realization `c.blocks` are those of its blocks, together with the
two presentations `B.Presents` of the residual keys. Both shapes are then derived: the original
one by `StarShapeStatement` on `c.blocks`, and the smaller one by `JacquetSelection.shape`
(`Langlands.Endoscopy.CoTempered.JacquetSelectionShape`) at a selection, in the same family `ρ`.
The two families of `JacquetChoice.liftB` are both `ρ`, and their conjugacy on the labels is
`SimConj.refl`. None of the data is a smaller case of the induction.

## Contents

- `JacquetModelB c C T D τ` (structure): the data of case (b) at `τ`. Its fields are
  - a key `y`, a presentation `p` at `y` and a tempered target `Z : JacquetTarget p T.L` with
    `occ : Z.occ = τ`;
  - a rank change `A : JacquetRank c.T p`, a trace catalog `cat`, counts `N`, a source
    `Q : StarSource (A.inducing cat) S Z.inducing` and a cuspidal line `δ`;
  - the hypotheses of `JacquetSelection.select` at `m := C.m − 1` and `n := 0`, apart from the
    retention of blocks and the positivity of `m`: `range`, `realization`, `inputs`, `line`,
    `recov`, `blocks` and `swapped`, with the types they have in `JacquetSelection.select`;
  - `comp`: for every selection `H : JacquetSelection c C T Z A N Q δ (C.m − 1) 0` and every
    proof `good` of `StarGoodBlocksStatement`, if the type of the larger case is good, a
    same-type comparison `JacquetChoice.Comparison (H.choice good) D` exists;
  - the Weil-label model `ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F
    c.X.D.factors.E) (c.X.dim b)`, with `deligne` (each `ρ b` is trivial on `SL₂`) and `traces`
    (for every block `j` of `c.blocks` and every `w`, the trace of `ρ (c.blocks.label j)` at
    `(w, 1)` is that of `(c.blocks.block j).φ` at `(w, 1)`);
  - the ordinary inputs of `JacquetChoice.liftB` for `ρ`: `onLine : JacquetOrdinary.OnLine c δ
    C.ρ ρ`, and `same` and `temp` on the retained segments `Q.m₀` and the tempered part `Q.φ`;
  - `presents : B.Presents c.pres.residual` and `presents' : B.Presents p.residual`.

  Apart from the model and the presentations, the fields are those of `JacquetSelectedB`.
- `JacquetModelB.shape`: under `StarShapeStatement` and `DirectSumLStatement`,
  `InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep c.X.D.factors.ψ₀) H.ρ
  (initialStrings c.X.φ₀)`; it is `StarShapeStatement` applied to `c.blocks`, `H.presents` and
  the model.
- `JacquetModelB.shape'`: under `StarGoodBlocksStatement`, `StarShapeStatement`,
  `DirectSumLStatement` and `InitialWeilMatchStatement`, for a selection
  `M : JacquetSelection c C T H.Z H.A H.N H.Q H.δ (C.m − 1) 0` and the parameter equality
  `TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`,
  `InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep H.A.ψ₀) H.ρ
  (initialStrings (residualB c.X.φ₀ C.ρ C.d C.m))`. It is `JacquetSelection.shape` at `M` with
  `H.presents'` and the model, rewritten along `H.occ` and the parameter equality.
- `JacquetModelB.lift`: from the statements `JacquetSelectStatement`,
  `JacquetTraceRowsStatement`, `StarGoodBlocksStatement`, `JacquetMarksStatement`,
  `JacquetWordStatement`, `JacquetInsertionStatement`, `InitialWeilMatchStatement`,
  `DirectSumLStatement`, `JacquetOrdinaryStatement` and `StarShapeStatement`, which this module
  does not prove, and from `H : JacquetModelB c C T D τ`, `hb : C.CaseB`, `T.Previous` and
  `TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`, it proves
  `Nonempty (StarLiftB c C T D τ)`.

  Proof: the parameter equality and `H.occ` turn `JacquetBlocks.retainsB C hb` into the
  retention hypothesis of `JacquetSelection.select`, and `0 < C.m − 1` follows from `hb`.
  `JacquetSelection.select` gives a selection `M`. `JacquetChoice.liftB` is applied to
  `M.choice good` with `H.comp M good`, `H.onLine`, `H.same`, `H.temp`, the shapes
  `JacquetModelB.shape` and `JacquetModelB.shape'` at `M`, the family `H.ρ` in both places and
  `SimConj.refl` for the conjugacy of the Weil values. This gives
  `Nonempty (StarLiftB c C T D Z.occ)`, and `H.occ` rewrites `Z.occ` to `τ`.
- `JacquetModelB.odd`: under the same ten statements, for a case `c`, a parabolic datum `P`, a
  table `T` with `T.Previous` and a swap `D`, if every `τ` allowed in the field `odd` of
  `StarBranchInputs` carries the data `JacquetModelB c C T D τ`, then the conclusion of that
  field holds. It applies `JacquetModelB.lift` at each such `τ`. With `R := L.ops G.extension`
  and `B := L.table G.extension`, its conclusion is the type of `StarBranchInputs.odd`, so it
  can be used as that field.

## What the module does not contain

The module does not construct the model `ρ` or prove its trace condition, and it does not
prove the presentations of the residual keys; they are fields.
