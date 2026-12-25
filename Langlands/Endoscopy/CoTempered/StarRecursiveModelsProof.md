# Proof of the recursive model comparison

The theorem `Langlands.Endoscopy.CoTempered.starRecursiveModels` proves
`StarRecursiveModelsStatement` of the module
`Langlands.Endoscopy.CoTempered.StarRecursiveModels`, with the same 28
universe parameters and the same hypotheses. The statement and its page
record the correspondence with Lemma 7.2.3 and §§7.4–7.6 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 124–125 and
129–136. The proof combines results already in the Library and needs no
new mathematical argument.

## Setting

The proof introduces the comparison lemmas `A : StarModelLemmas`, the
statements `StarShapeStatement`, `DirectSumLStatement` and
`JacquetCriterionStatement`, the local system `L`, the index `G`, the
standard modules `S`, the label type `W`, the marked case `c`, the
parabolics `P`, the Jacquet table `T`, the swap `D`, the preceding
derivative rule `prev : T.Previous`, the models
`H : StarRecursiveModels L c P T D` and the initial rows `init`. It then
gives the five fields of `StarBranchInputs L c P T D`.

## The five fields

**Initial rows.** The hypothesis `init` has exactly the type of the field
`initial`, so it is used unchanged.

**First derivative.** Assume `c.X` is not almost supercuspidal for `P`.
The field `H.first` gives a `StarFirstModel` `M` of the tempered occurrence
`D.occ`. `FirstWitnessRealization.ofSpectrum` is applied to the Jacquet
spectrum `T.spectrum` of the table at `D.occ`, with:

* the parameter equation `JacquetSwap.param`, which says that the multiset
  of blocks of `D.occ` in the table labels is `c.X.φ₀`;
* the field data, representation, attached supercuspidal lines, twist
  decomposition, Aubert reflection of exponents, Casselman inequality,
  parity, support and detection clauses of `M`. The fields `M.aubert` and
  `M.casselman` unfold by definition to the forms that `ofSpectrum`
  expects. The identification `M.model` of the representation with the
  model of `D.occ` is not needed for this step;
* the top derivative calculation `T.top` at each block `(ρ, d)` with
  `d ≥ 2` of the parameter of `D.occ`. The table gives it at every such
  block, so the hypothesis of multiplicity one is not used here.

Inside `ofSpectrum`, the derivative clause at a block of multiplicity one
follows from `JacquetSpectrum.system_deriv_ne_none_iff`. The derivative of
the system is defined exactly when the first Jacquet operator does not
kill the label of `D.occ`. The clause `detects` turns this into actual
occurrence in the Jacquet module of the representation. The result is a
`FirstWitnessRealization` for `T.system` at `D.occ`, as the field `first`
requires.

**Case (a).** `JacquetModelA.even` is applied to the lemmas `select`,
`trace`, `good`, `marks`, `word`, `insert`, `ordinary`, `matchWeil`, `sum`,
`projection` and `ambient` of `A`, the direct-sum, shape and criterion
statements, the data `c`, `P`, `T`, `D`, and the hypothesis `H.even`. Its
hypothesis and its conclusion range over the same objects as the field
`even` of `StarBranchInputs`:

* chains `C` in case (a);
* outputs `τ` with `T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ`,
  that is, the actual shorter occurrence reached from `D.occ` by
  `(t - d)/2` steps of the ascent along `C.ρ`;
* the residual equation
  `TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m`.

For each such `τ`, `H.even` gives either a `JacquetModelA` at `τ` or an
empty residual endpoint `JacquetEndpoint.Boundary`. In the first case
`JacquetModelA.even` uses `JacquetModelA.lift`, and in the second case
`JacquetEndpoint.Boundary.lift`. Both produce a `JacquetLiftA` at the same
`τ`.

**Case (b).** `JacquetModelB.odd` is applied to the lemmas `select`,
`trace`, `good`, `marks`, `word`, `insert`, `matchWeil` and `ordinary` of
`A`, the direct-sum and shape statements, the data `c`, `P`, `T`, `D`, the
rule `prev` and the hypothesis `H.odd`. Again the quantifiers match the
field `odd` of `StarBranchInputs`:

* chains `C` in case (b);
* outputs `τ` with `T.spectrum.prev C.ρ C.d D.occ = some τ`, the actual
  output of the preceding derivative at `D.occ`;
* the residual equation
  `TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m`.

`JacquetModelB.lift` turns the model at each such `τ` into a `StarLiftB`
at `τ`. The universe slot of `JacquetModelB` for the representation
universe of the packet table is instantiated at `max g r`, which is the
universe of `L.table G.extension`.

**Case (c).** The field `H.mixed` has exactly the type of the field
`mixed`, so it is used unchanged.

## Hypotheses used

All eleven fields of `StarModelLemmas` are used. `projection`, `sum` and
`ambient` occur only in case (a), and the other eight occur in both
cases (a) and (b). `JacquetCriterionStatement` is used only in case (a)
and the rule `T.Previous` only in case (b). The shape and direct-sum
statements are used in both cases. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.
