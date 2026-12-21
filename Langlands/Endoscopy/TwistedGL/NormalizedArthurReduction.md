# Reduction of the normalized twisted comparison

The module `Langlands.Endoscopy.TwistedGL.NormalizedArthurReduction` proves
`normalizedArthur_of_inputs`. This shows that `NormalizedArthurStatement`
(AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Theorem 1.9.1, p. 28, in the ordered string model of §§3.3–3.4,
pp. 66–73) follows from seven statements of the Library.

* `GenericIntertwining.BlockModels.JacquetExistence` (holomorphic Jacquet
  families on tempered blocks), at the universes `u` and `max u v`.
* `GenericIntertwining.BlockModels.TwistedWhittaker` (the normalized
  Whittaker equation of Theorem 1.8.1 on block models).
* `TemperedFromJacquetStatement`, which turns the two previous statements
  into `HasTemperedComparison`.
* `ArthurComparisonStatement`, the operator comparison under
  `HasTemperedComparison` for every family of block maps $e$ on the finer
  blocks.
* `RecoverRowMatchStatement`, which recovers `Strings.Matches` and block
  equivalences from one twisted match of unitary row quotients.
* `RowNormalizationStatement`, which chooses block maps normalized in both
  orders and for every row descent (`IsCommonNormalization`).
* `LeviQuotientNormalizationStatement`, which shows that two outer block maps
  normalized on the standard module of the outer Levi give the same tensor map
  and the same lower twisted value predicate.

The proof also uses the Library theorem `stringProjection` for the ordered
weights, the tempered weight blocks and the unitary row images, and
`localImageQuot_surjective` for surjectivity of the row projections. Wherever
the inputs use an additive character or a measure, the comparison uses the
given $\psi$ and its self-dual measure $\nu$.

## The two lemmas

`agreesWithArthur_of_arthurOperators` concerns a single standard projection
$d : I \to Y$. Assume `ComparesProjection` for outer block maps $b_0$ and
finer maps $e$, `ArthurOperators` for the same data, `IsLeviNormalized` for
$e$, and that the lower value predicates `IsTwistedValue` formed with $b_0$
and with another choice $b$ coincide. Then `AgreesWithArthur` holds for $b$.
The upper operator $U$ exists by `ComparesProjection`, and `ArthurOperators`
shows that it satisfies `IsWhittakerOperator`, whose second component is the
existence of a Whittaker functional with a Whittaker twist on $I$. The
unique lower value $V$ for $b_0$ is the unique lower value
for $b$, since the two predicates agree. For every Whittaker twist $T$ on $I$,
`ArthurOperators` applied to $U$ and $V$ gives that $V$ is an Arthur descent of
$T$ and equals every Arthur descent of $T$.

`agreesWithArthur_of_commonNormalization` starts from block maps $e$ with
`IsCommonNormalization` and `ArthurDiagram`. The diagram contains a unique
row descent $b_0$ of $e$ (`IsRowDescent`), and the third component of
`IsCommonNormalization` gives `IsNormalizedLeviQuotient` for $b_0$, so
normalized outer maps exist. For any normalized $b$,
`LeviQuotientNormalizationStatement` (applied with tempered rows, antitone
weights and surjective row maps) gives the equivalence of the lower value
predicates for $b_0$ and $b$. The comparison of the projection and of the
operators for $b_0$ come from `ArthurDiagram`, and the normalization of the
reordered maps from the second component of `IsCommonNormalization`.
The first lemma then gives `AgreesWithArthur` for $b$.

## The main theorem

Fix the data of `NormalizedArthurStatement` and a twisted match $J_0$ of
unitary row quotients. `stringProjection` shows that the weight blocks
$\delta$ are tempered rows. `RecoverRowMatchStatement` gives
`Strings.Matches` $\sigma$ and, for every matched realization, block
equivalences between the rows. `TemperedFromJacquetStatement`, applied to
`JacquetExistence` and `TwistedWhittaker`, gives `HasTemperedComparison`, so
`ArthurComparisonStatement` applies. It supplies regular row families, the
unique reordering value, the permutation $\rho$ with the two identities of
the Weyl elements, the standard projection property of
`langlandsProjection` and matched data $\delta',J',q'$.

For row families $Q$, a reordering value $R$ and matched data $\delta',J',q'$,
`stringProjection` shows that the row images $J$ are unitary row quotients, so
`RecoverRowMatchStatement` supplies block equivalences on the finer blocks.
`RowNormalizationStatement` then gives maps $e$ with `IsCommonNormalization`,
and `ArthurComparisonStatement` gives `ArthurDiagram` for every $e$, which
proves the first conclusion. The second conclusion is
`agreesWithArthur_of_commonNormalization` for this $e$, with the antitone
row weights from `stringProjection` and the surjectivity of the row
projections from `localImageQuot_surjective`.

The axioms of `normalizedArthur_of_inputs` are `propext`, `Classical.choice`
and `Quot.sound`.
