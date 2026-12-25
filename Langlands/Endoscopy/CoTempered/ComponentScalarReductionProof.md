# From component-tempered data to scalar action

`componentScalarReduction` proves `ComponentScalarReductionStatement`. It applies
`componentScalarReductionOf` to the Library theorems `aubertRestriction`, `aubertPairs`,
`starSummand`, `localHalving` and `localTower`. Those theorems prove
`AubertRestrictionStatement`, `AubertPairsStatement`, `StarSummandStatement`,
`LocalHalvingStatement` and `LocalTowerStatement`. The proof uses only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Multiplicity freeness

`ComponentTemperedInput` gives `ComponentTemperedSubset` at every tempered key up to
the degree of `G`. Its map from occurrences to the support of the packet is a
bijection, so its injectivity makes the packet at such a key multiplicity free
(`free`). Let `X` be an Aubert row assigned by the duality `J` (`AssignedBy`). The
assignment is an equivalence from the occurrences of the old packet `X.swap.old`
onto those of the packet at the key of `X`. It matches the label of each image with
the `J`-dual of the old label. `J` is injective, and the old labels transport
injectively to labels at `X.swap.original`, along the equality of the groups of the
two keys. The packet there is multiplicity free, so the packet at the key of `X` is
too (`dualFree`). For induction data into a multiplicity-free packet,
equal constituent labels determine the marked occurrence. So the data is multiplicity
free and disjoint (`counted`).

## One maximal stage

Fix a presentation with `t = 1` that is realized, together with a splitting. Assume the
`DiagramStages` inputs: a co-tempered parameter of degree at most that of `G`, its
Aubert row `X`, independence at `X.swap.original`, paired inductions and star tests.
The private lemma `reflection` derives the reflection action on every summand in four
steps.

1. `PacketInput` gives the tempered relations at `X.swap.original`, whether the index
   is `G` itself or of smaller degree (`atTempered`). They include `Paired`, `ECR2`
   and `ALIR`.
2. For distinct summands of one class, `compare` unpacks the paired induction models.
   The theorem `actsOfALIR` then gives the action on the tempered induction data,
   using `counted`, independence and `finiteActionOrder`. The result is an
   `AubertPair`, and the second part of `AubertPairsStatement` turns these pairs into
   `ComparesPairs`.
3. The second part of `AubertRestrictionStatement` passes injectivity of the pairing
   from `X.swap.original` to the co-tempered key. The input is the pairing bijection
   at the tempered key.
4. Using multiplicity freeness at the key of `X`, `StarSummandStatement` turns the
   star tests into a distinguished summand. Every presented key is `Paired`
   (`paired`). The sign `B.sign x j s` is the pairing character of `j` evaluated at
   the class of `s` modulo the central relations. The coefficients of `s` have
   characteristic two, so `s + s = 0` and each sign squares to one. The second
   part of `LocalHalvingStatement` then gives `OnSummand` for `flipAll` on every
   summand.

## Assembly

The second part of `LocalTowerStatement` is applied with the maximal tests
`DiagramStages R G U` and the stage result above. It also takes multiplicity freeness
of the packet at `G.key ψ` (`dualFree` for `U.source (G.key ψ) le_rfl c`), the given
compatibility and the given towers. It yields `R.Scalar (G.key ψ)`.
