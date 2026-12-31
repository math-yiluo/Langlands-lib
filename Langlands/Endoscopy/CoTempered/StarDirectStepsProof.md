# From the initial equation and Jacquet data to all packet steps

`starDirectSteps` proves [StarDirectStepsStatement](StarDirectSteps.md) for
all its universe parameters. The conclusion is a choice of
[packet induction steps](StarPacketFamily.md) on the system cut at
`G.degree`, in the scope of the restricted common field. The initial scalar
equation remains a hypothesis of `StarDirectModels` for the almost
supercuspidal branch of each matched row.

## Completing the Weil labels

Fix a packet case `c`. Its range condition turns the given equivalence
`W ≃ A.P.Label` into an equivalence $a$ from $W$ to the Weil
labels of this case. Let $I$ be the finite set consisting of the marked GL
block and the labels of all residual blocks. Both $a$ and `c.blocks.basis`
are injective on $I$. By `Equiv.Perm.exists_extending_pair` there is a
permutation $\sigma$ of the target such that
$\sigma(a(j))=\mathrm{basis}(j)$ for all $j\in I$. The composite is
surjective and preserves the `gl` and `weil` identities. Replacing the
basis in the block realization gives a case `d` with `d.X = c.X`, so the
steps constructed for `d` apply to the original scalar datum.

## Matching the actual table

The proof uses the `Row` and `Table` conclusions of
[`starComponentPower`](StarComponentPowerProof.md). Both take
`L.ComponentTemperedInput G`, the table pairings and the in-range spectral
comparison. With the row lemmas, common field, Aubert family and row models,
`Row` chooses labels `Z` for `d` before the Jacquet operators are known.
It also gives a matching rule for every table on `Z.M` satisfying `Previous`.

At these labels `StarDirectModels` provides Jacquet data `J` and segment
geometry. To obtain `StarPowerGeometry`, the proof keeps the geometric
fields through the derivative diagrams and derives the restrictions at a
vanishing full power of odd multiplicity. Each occurrence of the cut table
carries a degree bound. Thus at a tempered key the injective part of the
original pairing bijection identifies the underlying occurrences, and
subtype extensionality identifies the cut occurrences. With this
injectivity, the trace catalog, presentations and tempered labels,
[`starOddRestriction`](StarOddRestrictionProof.md) applies `tableSeparation`
and the one-pair laws of the segment geometry to obtain the restrictions.

Now `Table` uses the power lemmas, the Jacquet criterion and this geometry
to give a table `T₀` with labels `Z.M`, `J.Actual T₀.jac` and `T₀.Previous`.
The matching rule yields a row `H` with `H.T = T₀`. Substitution transports
the actual multiplicity assertion to `H.T.jac`, so the branch hypothesis
applies to this very row.

## One choice of parabolics for all five clauses

The proof assembles `StarJacquetRules`, `StarModelLemmas` and
`JacquetInduction.Rules` from the imported comparisons. For the parabolics
`P` supplied at `H`, the following clauses hold together.

* In the almost supercuspidal case the branch hypothesis gives the scalar
  equation directly.
* Otherwise the first derivative model at `H.D.occ` gives a witness via
  `FirstWitnessRealization.ofSpectrum`. The generator square and top
  derivative identities give the Jacquet criterion. The swap values and
  length parity give the corrected generator values.
* In case (a), `JacquetInduction.modelA` converts the induction data of
  `JacquetRecursion.even` at the successful ascent. The proof passes the
  alternative endpoint boundary through unchanged. `JacquetModelA.even` and
  [`jacquetPacketA`](JacquetPacketA.md) then give `Smaller`.
* In case (b), `JacquetInduction.modelB` uses the Weil family of `d` and
  `H.previous` at the preceding derivative. `JacquetModelB.odd` and
  [`starPacketB`](StarPacketB.md) give `Smaller` with the same previous
  power property as input.
* In case (c) the branch hypothesis gives `StarPacketMixed` directly.

In both decreasing cases `Smaller` includes strict decrease of the inducing
degree and the implication from the smaller equation to the original one.
It allows a member of the family or the specified degree-zero endpoint.
Finally `choose` collects `P` and the five clauses over all cases to
construct `StarPacketSteps`.
