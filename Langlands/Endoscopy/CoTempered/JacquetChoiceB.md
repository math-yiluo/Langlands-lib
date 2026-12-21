# The lift of the inductive case (b) at the chosen inducing occurrence

Module `Langlands.Endoscopy.CoTempered.JacquetChoiceB`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)", pp. 131–132,
with Corollary C.5.2 for the change of `φ_{π₀}`.

In case (b) (`StarChain.CaseB`: `d = 2` or the predecessor block `(ρ₁, d − 2)` is present, the
sign at `d` is opposite to the formal value at `d − 2`, and the multiplicity `m` of `ρ₁ ⊠ S₁ ⊠ S_d` is odd and greater than one), the
induction applies the derivative of order `m − 1` at `(ρ₁, d)`. The statement
`StarPacketBStatement` (`Langlands.Endoscopy.CoTempered.StarPacketB`) takes as a hypothesis a
lift `StarLiftB c C T D τ` at the occurrence `τ` that this derivative produces. A
`JacquetChoice c C T Z A N Q δ m n` (`Langlands.Endoscopy.CoTempered.JacquetChoice`) records the
smaller packet case `b` at the inducing occurrence `Z.occ`, after the segments
`removed δ C.d m n` are removed from the standard multisegment. This module takes `m := C.m − 1`
and `n := 0`, the removal of case (b), and builds the lift at `Z.occ` from it.

## Contents

- `JacquetChoice.starLiftB` (definition): a term of `StarLiftB c C T D Z.occ`, the last
  universe of `StarLiftB` being that of the marked members produced by `JacquetChoice.marks`.
  Its arguments are, in order:
  - the statements `JacquetMarksStatement`, `JacquetWordStatement` and
    `JacquetInsertionStatement`, used by `JacquetChoice.marks`, and
    `InitialWeilMatchStatement`, `DirectSumLStatement` and `JacquetOrdinaryStatement`, used by
    `JacquetOrdinary.OnLine.split`. This module does not prove them;
  - `P : JacquetChoice c C T Z A N Q δ (C.m − 1) 0`, a swap `D` of the larger case,
    `hb : C.CaseB` and `prev : T.Previous`;
  - `comp`: if the type of the larger case is good, a same-type comparison
    `JacquetChoice.Comparison P D` exists;
  - `L : JacquetOrdinary.OnLine c δ C.ρ ρ`: the chosen cuspidal line `δ` and the base `ρ` have
    the same Weil label `C.ρ`, with the self-duality used in the standard module;
  - `same` and `temp`, the hypotheses of `JacquetOrdinary.OnLine.split` on the retained
    segments `Q.m₀` and the tempered part `Q.φ`;
  - `hχ`, `hχ'` and `hρ`, the hypotheses of `StarChangeB.ofPairShape` for `X := c.X.D`,
    `ψ₀' := A.ψ₀`, `φ₀ := c.X.φ₀`, `l := C.ρ`, `d := C.d` and `μ := C.m`: `φ_{ψ₀}` has the
    initial-family shape of `c.X.φ₀` on the base `ρ`, `φ_{ψ₀'}` has the shape of
    `residualB c.X.φ₀ C.ρ C.d C.m` on a base `ρ'`, and the two bases have simultaneously
    conjugate Weil values on the labels of `residualB c.X.φ₀ C.ρ C.d C.m`.

  The fields are filled as follows. The smaller case, its swap and `target : E.occ = Z.occ`
  are `P.b`, `P.E` and `P.target`; `label`, `residual`, `generator` and `same` are the fields
  of `P` of the same names, and `dim` is `P.dim` evaluated at each label. The parameter change
  is `StarChangeB.ofPairShape` applied to `A.ψ₀`, `A.φπ₀` and `P.factors`. Its last hypothesis,
  the block sum `φ_{π₀} = φ_{π₀'} ⊕ Q` with `Q` of shape
  `JacquetSegments.pairs C.ρ C.d (C.m − 1) 0`, is the output of `JacquetOrdinary.OnLine.split`
  at `k := C.m − 1` and `s := 0` with `P.parts`. The bounds `C.m − 1 ≤ C.m` and `1 < C.m` come
  from the definition of `C.m` as the multiplicity and from `hb`. For `marks`, `comp` gives a
  comparison; then `JacquetChoice.marks` (with `0 < C.m − 1` and `L.labels`) gives marked
  members `M`, `M'` whose second conclusion, at `C.CaseB`, `m = C.m − 1`, `n = 0` and
  `T.Previous`, is the required equation
  `T.spectrum.prev C.ρ C.d (M.T.dual M.summand) = some (M'.T.dual M'.summand)` in the odd case
  with no block of label `c.X.block`.
- `JacquetChoice.liftB`: under the same hypotheses,
  `Nonempty (StarLiftB c C T D Z.occ)`, from `JacquetChoice.starLiftB`.
