# Proof of the Jacquet powers for component tempered packets

`Langlands.Endoscopy.CoTempered.starComponentPower` proves
[`StarComponentPowerStatement`](StarComponentPower.md) at all of its universe
parameters, in the order of the statement:
`u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂`. The statement is a
derived form of the induction of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§§7.2–7.6. Its tempered packet hypothesis is
`LocalSystem.ComponentTemperedInput`. The statement is the conjunction of
`StarComponentPower.Row`, `StarComponentPower.Table` and
`StarComponentPower.Steps`. The proof term is the triple of the private
theorems `makeRow`, `makeTable` and `makeSteps`. The proof uses no
hypotheses beyond those of the statement, and its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Relation to the proofs under `TemperedInput`

The three parts have the form of `StarPowerRowStatement`,
`StarPowerTableStatement` and `StarPowerStepsStatement`, with the hypothesis
`L.TemperedInput G` replaced by `L.ComponentTemperedInput G`. The Library
proves those three statements by `starPowerRow`, `starPowerTable` and
`starPowerSteps`, in the modules `StarPowerRowProof`, `StarPowerTableProof`
and `StarPowerStepsProof`. Those proofs take the injectivity of table codes
and the good parity of packets with a common label from the field
`spectral : StarSpectralStatement` of `StarRowLemmas` and of
`StarPowerLemmas`. `StarSpectralStatement` assumes `L.TemperedInput G`, so it
does not apply here. The two hypotheses differ only in the condition on the
classes of the support. `PacketTable.TemperedSubset` asks that they be
tempered. `PacketTable.ComponentTemperedSubset` asks for
`LocalGroup.ComponentTempered`, which is unitarity when the group is
`LocalGroup.AbelianIndexTwo` and temperedness otherwise. The remaining
conditions are the same: the character relations of `LocalSystem.Character`,
bijectivity of the map to the support and the character extending the
pairing. The spectral argument uses only these remaining conditions.

This file therefore proves the two conclusions of `StarSpectralStatement`
under the component hypothesis (the private theorem `spectral`), by the
argument of `starSpectral` in `StarSpectralProof`. It never uses the field
`spectral` of the lemma bundles. Apart from this, `makeRow`, `makeTable` and
`makeSteps` are the proofs `starPowerRow`, `starPowerTable` and
`starPowerSteps` with the following replacements:

* `makeRow` and `makeTable` call `spectral` where those proofs call
  `lem.spectral`;
* `makeSteps` calls `makeRow` and `makeTable` where `starPowerSteps` uses its
  hypotheses `StarPowerRowStatement` and `StarPowerTableStatement`. `Steps`
  does not take these two hypotheses.

## Spectral separation under the component hypothesis

**One key.** The private lemma `atKey` takes a tempered key `x` at `K` with
`x.G.degree ≤ G.degree`. `L.ComponentTemperedInput G` gives
`L.Character x.G x.ψ` and `ComponentTemperedSubset` at `x` for `L.table K`.
The ECR1 component of `L.Character` is `(L.transfer K).ECR1 x`. Bijectivity of
the map to the support in `ComponentTemperedSubset` makes the label map of
the packet at `x` injective.

**The sum of the rows.** The private lemma `row_sum` assumes ECR1 at `x` and
`Generic.TemperedBlocks (B.P x)`. In the finite span `StarSpectral.space D x`
it proves

`∑ j, vec D x (some j) = [G : G°] • vec D x none`.

Here `j` runs over the occurrences of the packet and `[G : G°]` is
`ECR.Kind.index` of the kind of the group. The identity is checked at each
principal matching pair `p`. ECR1 rewrites the twisted character as
`ECR.Spectrum.connectedValue`, which is `Spectrum.distribution` at `s = 0`.
`Generic.TemperedBlocks.sArthur_eq_zero` gives `sArthur = 0`, so each pairing
is evaluated at zero and equals one. Multiplying by the nonzero index gives
the identity.

**No common label.** The private lemma `disjoint` assumes
`StarSpectral.Comparison D x y`, ECR1 and tempered blocks at both keys. Let
`F` be the sesquilinear form of the comparison. On the two sums of `row_sum`,
`F` is a multiple of its value on the two twisted rows, which is zero. By
additivity its real part is also the double sum of the real parts of
`F (vec D x (some i)) (vec D y (some l))`. All of these terms are
nonnegative. A common group and class at `(j, k)` makes the term at `(j, k)`
positive, a contradiction.

**The two conclusions.** Let `B` be `(StarBounded.cut G.degree L).table K`.
Take `σ : TableOcc B`, a tempered key `y` and an occurrence `j` at `y` with
`σ.code` equal to the group of `y` and the label of `j`.
`PacketTable.group_eq` gives `σ.key.G = y.G`. If `σ.key ≠ y`, then
`StarSpectral.InRange` gives a comparison of `σ.key` and `y`, where
`TableOcc.good` supplies the good parity at `σ.key`. `atKey` supplies ECR1 at
both keys, with the degree bounds carried by the occurrences of the cut
table. `LocalSystem.presents` supplies the tempered blocks. Then `disjoint`
contradicts the common label, so `σ.key = y`. Good parity at `y` follows. For
injectivity of `TableOcc.code`, two occurrences with the same code have the
same key, and label injectivity from `atKey` identifies the underlying
occurrences.

## Row matching

`makeRow` introduces the hypotheses of `Row`. The good parity clause is the
second conclusion of `spectral` at `G.extension`. `StarTablePairings L G` is
restricted to the cut system `R = StarBounded.cut G.degree L`, since an
occurrence of the cut table is an original one together with its degree
bound. `lem.family` transports the assignment of the Aubert family `U` to
`StarBounded.family U`. `lem.bases` on the restricted Weil labels, with the
fullness of the row models and the equivalence `W ≃ A.P.Label`, gives an
embedding of `W` into the classes. `lem.swap` (`StarFieldSwapStatement`) then
chooses the table labels, segment labels, block trace catalog, coordinate and
tempered label clauses, and the marked and ordinary equalities. These form
the `StarRowLabels`.

For a table `T` with `T.L` equal to these labels and `T.Previous`, the last
conclusion of `lem.swap` gives the co-temperedness, the swap `D`, its
comparisons and `D.dual = U'.J`. The permutation of `TableIrr` is the inverse
of `Equiv.sigmaCongrRight` of the fiberwise duality bijections. After this
rewriting, `JacquetHead.Action D.dual perm` holds by definition. The
`StarPowerRow` built from `T` has `T` as its table, by `rfl`.

## The Jacquet table

`makeTable` takes the code injectivity from the first conclusion of
`spectral` at `K`. It restricts the pairing bijections to the cut table and
takes actual operators `jac` from `lem.operators`. For an occurrence `σ` and a
block `(ρ, d)` with `2 ≤ d`, `A.lower` gives the lowered tempered key.
`lem.cut` gives a shortening `C` with its degree drop and route, so both keys
are in range. When the target group is even orthogonal, the private lemma
`kind_of_family` shows that the source group is even orthogonal too, and
`lem.twist` gives the determinant twist comparison. `A.diagrams` gives the
diagrams and the stable scalar recursion, whose `supported` form removes the
scalars. `lem.power`, with the independence from `lem.independence`, then
gives the top derivative. The table `⟨M, code, jac, top⟩` has labels `M` and
actual operators. `JacquetTable.previous_of_restrict` gives its previous
power from the Jacquet criterion and `A.restrictions`.

## The induction steps

`makeSteps` fixes a case `c`. The equivalence `W ≃ A.P.Label` and the range
condition of `c` give an equivalence `a` from `W` to the Weil labels of the
case. `Equiv.Perm.exists_extending_pair` gives a permutation `σ` such that
`b = a.trans σ` agrees with `c.blocks.basis` on the marked block and on the
labels of the residual blocks. Replacing the basis by `b` gives a case `d`
with the same data as `c` and a surjective labeling.

At `d`, `makeRow` gives row labels `Z`. `StarPowerModels` gives Jacquet data,
geometry and the branch assertion. `makeTable` gives a table `T₀` on `Z.M`
with actual operators and `T₀.Previous`, and row matching gives a row `H` with
`H.T = T₀`. The branch assertion at `H` chooses the parabolics `P`. Then:

* in the almost supercuspidal case, `InitialBranchStatement`, applied to
  the MVW, moves, packing and bounded statements, the Jacquet projection of
  the models and the bounded data of the row, gives the initial comparison;
  `lem.initialBranch` and `lem.initial` then give the scalar equation;
* otherwise `FirstWitnessRealization.ofSpectrum` and the Jacquet criterion
  give the derivative data;
* in case (a), `lem.packetA`, `JacquetModelA.even` and
  `JacquetInduction.modelA` give the smaller comparison, and the endpoint
  boundary alternative is kept;
* in case (b), `lem.packetB`, `JacquetModelB.odd` and
  `JacquetInduction.modelB` give it with `H.previous`;
* case (c) is the mixed comparison of the branch assertion.

The tactic `choose` collects the parabolics and the five clauses over all
cases into a `StarPacketSteps`. The geometric models, the bounded initial
data and the branch models remain hypotheses of `Steps`.

The theorems raise `maxHeartbeats` to finite limits: `1200000` for
`spectral`, `3000000` for `makeRow`, `2000000` for `makeTable` and `8000000`
for `makeSteps`.
