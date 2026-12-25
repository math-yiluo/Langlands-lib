# Proof of the induction steps on the actual Jacquet table

The theorem `starPowerSteps` proves `StarPowerStepsStatement` at all of its
universe parameters, in the order of the statement. The statement is a
conditional construction of the packet induction steps `StarPacketSteps` of
§§7.2–7.6 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3): the initial
(almost supercuspidal) case of §7.3 and the inductive cases (a), (b) and (c)
of §§7.4–7.6. The proof follows the route of AGIKMS only in its division into
these cases; it is an assembly of the implications that the statement takes
as hypotheses. It uses the Library declarations
`FirstWitnessRealization.ofSpectrum`, `JacquetModelA.even`,
`JacquetModelB.odd`, `JacquetInduction.modelA` and `JacquetInduction.modelB`
and Mathlib's `Equiv.Perm.exists_extending_pair`.

Throughout, `R = StarBounded.cut G.degree L` is the restriction of the local
system to the degree of `G`, `F = StarBounded.field G.degree A` is the
corresponding common field, and the cases are the `StarPacketCase`s of
`R.ops G.extension` in the range `starScope R G (F.domain (R.ops G.extension))`.
The assembly of the five clauses below is the same as in the Library's proof
`starJointSteps` of `StarJointStepsStatement`. What differs is the source of the
Jacquet table, which here is constructed by `StarPowerTableStatement`, and the
source of the initial comparison, which here is derived by
`InitialBranchStatement` from the bounded data `StarPowerInitial`.

## The choice of names

Fix a case `c`. The labeling `c.blocks.basis` of the Weil classes by `W` is
only injective, while `StarPowerRowStatement`, the table construction and
`StarPowerModels` concern cases with a surjective labeling. The range condition
of `c` identifies the Weil labels of the case with `A.P.Label`, so the
hypothesis `Nonempty (W ≃ A.P.Label)` gives an equivalence `a` from `W` to the
Weil labels of the case. Let `F₀` be the finite set of labels consisting of the
marked block `c.X.block` and the labels `c.blocks.label j` of the blocks of the
residual parameter. `Equiv.Perm.exists_extending_pair`, applied to the
injective restrictions of `a` and of `c.blocks.basis` to `F₀`, gives a
permutation `σ` of the Weil labels with `σ (a x) = c.blocks.basis x` for
every `x ∈ F₀`. The equivalence `b = a.trans σ` therefore agrees with
`c.blocks.basis` on `F₀`.

Replace `basis` by `b` in `c.blocks` and keep its other fields. The fields
`gl` and `weil` involve `basis` only at `c.X.block` and at the labels
`c.blocks.label j`, so they carry over by these two agreements. The resulting
case `d` has the same data `X`, key, presentation and marked occurrence as `c`,
and its labeling is surjective. Every conclusion below is about `d.X`, which is
`c.X`, so it is a conclusion for `c`.

## One table for all branches

For the case `d` and its surjective labeling:

1. `StarPowerRowStatement`, applied to `lem.rows`, the tempered input, the
   pairings, the spectral comparison in range, `A`, `U`, the row models and
   the names, gives row labels `Z` together with the following property:
   every Jacquet table `T` with `T.L = Z.M` and `T.Previous` is the table of
   some `StarPowerRow` with labels `Z`.
2. `StarPowerModels` at `d` and `Z` gives Jacquet data `J`, geometric data
   `StarPowerGeometry` for `J` with the labels `Z.M` and the basis
   `d.blocks.basis`, and the branch assertion for every row whose operators
   are actual for `J`.
3. `StarPowerTableStatement`, applied to `StarPowerLemmas`, the Jacquet
   criterion `lem.rules.criterion`, the same tempered input, pairings and
   spectral comparison with `K = G.extension`, the basis `d.blocks.basis`, the
   labels `Z.M`, the data `J`, the catalog `Z.catalog`, the tempered block
   labels of `Z` at a chosen coordinate system of each tempered key, and the
   geometric data, gives a table `T₀` with `T₀.L = Z.M`, operators
   `T₀.jac` that are actual for `J`, and `T₀.Previous`.
4. The property of step 1 at `T₀` gives a row `H` with `H.T = T₀`.

Since `H.T` is exactly `T₀`, the branch assertion of step 2 applies to `H`,
and it gives a single choice of parabolics `P` for the case together with
`StarPowerInitial H P` in the almost supercuspidal case, `StarFirstModel`
otherwise, `JacquetRecursion` and the case (c) comparison. All four are
stated on the operators `T₀.jac`, the swap `H.D` and the permutation `H.perm`
of the same row. Below `T = H.T`, `D = H.D` and `M = lem.models`.

## The initial case

Assume `d.X.Almost P`. Let `N`, `I`, `Y` be the negative and induction
operators and the negative models of `StarPowerInitial H P`.
`InitialBranchStatement` is applied to `InitialMVWStatement`,
`InitialMovesStatement`, `InitialPackingStatement`, the Jacquet projection
statement `M.projection` and `InitialBoundedStatement`, at the case `d`, the
parabolics `P`, the table `T`, the swap `D`, the segment labels `Z.Z`, the
permutation `H.perm` and the operators `N`, `I`. Its remaining inputs are:

* the negative models `Y` and the identification of their parabolics with `P`;
* the standard module moves `InitialMoves.Inputs S Z.Z.f Y.N`;
* the bounded inputs `InitialBranch.Inputs S Z.Z.f T H.perm N I`;
* the exclusion of bad parity at coincident tempered labels, which is the field
  `nobad` of the row;
* the unitary line at an odd good marked block whose length-one block is
  absent, and the two families of Aubert derivative identities at the
  classes `initialOnes` and `initialGaps` (with the rank-one identity in the
  second family), all from `StarPowerInitial`.

The second component of its conclusion is a witness of
`InitialBranchComparison d P T D Z.Z H.perm N I`; the first, `T.Previous`, is
already the field `previous` of the row. Then `StarInitialBranchStatement`
(`lem.initialBranch`) takes this comparison together with the presentations of
the bounded table, `T.Previous`, the catalog of `Z`, the action of `H.perm` on
the dual of `D`, the tempered labels of `Z` read through the equality
`H.labels : T.L = Z.M`, and the ambient comparison of the row at a good marked
block. It gives the initial table inputs and the ordinary and same-table rows,
from which `StarPacketInitialStatement` (`lem.initial`) gives the scalar
equation `d.X.D.Equation`.

## The derivatives

Assume that `d.X` is not almost supercuspidal for `P`. The first model
`StarFirstModel` gives a first witness. `FirstWitnessRealization.ofSpectrum`
on the spectrum of `T`, the selected occurrence `D.occ` and the fields of the
first model, together with the Jacquet criterion `lem.rules.criterion` applied
to the spectrum of `T`, gives `StarCaseData.Derivatives d.X P`. The values on the selected occurrence come
from the parity of lengths of `d`.

## The two recursive cases

* **Case (a).** `JacquetPacketAStatement` (`lem.packetA`) reduces the clause
  `d.X.Smaller` to the hypothesis of `JacquetModelA.even`. Given an actual
  ascent `τ` of the selected occurrence with the parameter `residualA`,
  `JacquetRecursion.even` gives one of two alternatives. Either there are a
  Jacquet induction from `τ`, the original data of the Weil family and the
  vanishing condition `JacquetOccurrence.Outside` at every intermediate
  ascent (the operator `T.jac ρ e` vanishes on it at each length `e ≥ 2` for
  which `(ρ,e)` is not a block of its parameter); then
  `JacquetInduction.modelA` builds the required model. Or there is the
  endpoint alternative `JacquetEndpoint.Boundary`, which `JacquetModelA.even`
  accepts unchanged.
* **Case (b).** `StarPacketBStatement` (`lem.packetB`), with the predecessor
  property `T.Previous`, reduces the clause to the hypothesis of
  `JacquetModelB.odd`. At the predecessor `τ` of the selected occurrence with
  the parameter `residualB`, `JacquetRecursion.odd` gives a Jacquet induction
  and the vanishing condition `JacquetOccurrence.Outside` at `τ`, and `JacquetInduction.modelB`, with the Weil
  family `d.blocks.weilFamily` and `T.Previous`, builds the required model.

## Case (c) and the conclusion

In case (c) the branch assertion already states `StarPacketMixed` for
`d.X = c.X`, and it is used as it is.

The five clauses hold for every case with the parabolics chosen for it. The
tactic `choose` selects these parabolics and clauses as functions on the
cases, and they are the fields `parabolics`, `initial`, `derivatives`,
`caseA`, `caseB` and `caseC` of `StarPacketSteps`.

The proof uses no hypotheses beyond those of the statement. In particular the
geometric data, the branch models and the bounded initial data remain inputs,
and the theorem does not assert an unconditional scalar intertwining relation.
