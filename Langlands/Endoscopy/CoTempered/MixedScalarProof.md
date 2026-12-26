# Deriving the original scalar from the mixed comparison

`mixedScalar` proves [MixedScalarStatement](MixedScalar.md). It implements the
induction step of §7.6 for a case (4c) chain `C` whose row has an inner
presentation, and it combines `mixedKeys` ([MixedKeysStatement](MixedKeys.md)),
`mixedLift` ([MixedLiftStatement](MixedLift.md)), `starPacketC`
([StarPacketCStatement](StarPacketC.md)), `starMixedAction`
([StarMixedActionStatement](StarMixedAction.md)) and
`PacketTable.Transfers.Operators.multiplicativeAction`
([MultiplicativeActionStatement](../Classification/MultiplicativeActionStatement.md)).

## The three smaller keys

`MixedScalar.Models` supplies coordinates `A`. For the names `A.names`, with
the identity as the duality on labels, `mixedKeys` constructs the two exchanged
presentations: `P.p` of the key `P.x`, built from the original GL factor, and
`P.q` of `P.y`, built from its swap. The pair records that the degree drops
strictly, `P.x.G.degree < c.key.G.degree` (`P.smaller`), and that the second
key has the same group, `P.y.G = P.x.G` (`P.group`).

For every key `z` with `z.G.degree ≤ P.x.G.degree`, the second clause of
`L.PacketInput c.key.G` applies at the strictly smaller degree. Its
relations at `z` end with the local intertwining relation
`(L.ops K).ALIR z`, whose compatibility assertion gives, for each
presentation of `z`, counts and a realization of the induction. This gives
counts `N` with a realization of `P.p` and counts `H` with a realization of
`P.q`. For these, `Models` supplies the existence inputs, the normalization
`PacketCoordinates.Normalized (L.ops K) P.p` and an inner presentation `p` of
a key `z` with `z.G.degree ≤ P.x.G.degree`. The same argument at `z` gives
counts `Z` with a realization of `p`, and `Models` then gives a row `R` and
the ordered products and comparisons for every choice of models.

## The models of the row

The two diagonal keys `R.d` and `R.e` have tempered parameters. Their groups
are `P.q.residual.G` and `P.y.G`, whose degrees are at most
`c.key.G.degree` by `residualBound` and the inequality above. The private
lemma `diagonalMembers` therefore applies `L.TemperedInput c.key.G`: the
tempered subset assertion makes every class in the support tempered, and
each member of the packet is tempered because its label lies in the
support. This gives `TemperedMembers` for both keys.

The finite group of `MixedFiniteAction` is the normalizer `P.p.Normalizer`
with its word map. For each class, the three parts of the normalization,
normalized identity, natural composing translates and multiplicativity of
the extension, are the hypotheses of `multiplicativeAction`, which gives
the action of the normalizer on the induced space. With the realizations
these choices give `StarMixedModels` through `R.models`, and `Models` gives
`MixedLift.Orders` and `MixedLift.Realizations` for them.

## The lift

`mixedLift` is applied to the components of `MixedLift.Lemmas`, the chain
condition, the packet input, `StandardRange`, `BlockTraceCatalog`, the pair
`P` and its realized counts, the existence inputs, the original Weil
coordinates `A.ρ` with their size, Jacquet basis and block traces, the
catalog identity of `A`, the normalization, the models, the selection input
`R.I`, the vanishing `R.outside` at missing lengths and the two conclusions
of `Models`. This gives `Nonempty (StarLiftC L c C)`, the first conclusion.

## The original equation

`starPacketC`, applied to `StarCaseCLemmas`, the chain condition, the
packet input and this lift, gives `StarPacketMixed`: a smaller marked
diagram `M` with its key data, the scalar equation `Acts` on the copies of
the marked summands of the smaller presentation, the specialization of `M`,
the commutation of its two paths up to a nonzero scalar to which the
ratio of factors extends at zero, and the implication from the smaller
equation to `c.X.D.Equation`. `starMixedAction`, with
`OneBlockStatement` from `MixedLift.Lemmas` and `StarSummandStatement` from
`StarCaseCLemmas`, restricts that action to the marked summand, giving
`M.Acts`. The scalar component of `StarCaseCLemmas`
([StarScalarStatement](StarScalar.md)) turns `M.Acts` into the smaller
equation, using the specialization, the extension at zero and the path
identity. The implication of `StarPacketMixed` then gives `c.X.D.Equation`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§7.6 on pp. 132–137 and Corollary 6.5.2. The Lean proof assembles the
components named above; it does not follow the source line by line.
