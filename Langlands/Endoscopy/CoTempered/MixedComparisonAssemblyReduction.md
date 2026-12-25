# Reduction of the mixed comparison assembly

Module `Langlands.Endoscopy.CoTempered.MixedComparisonAssemblyReduction`.

`MixedComparisonAssemblyStatement` (module `MixedComparisonAssembly`) is AGIKMS Lemma 4.4.4
for an ordered pair `(y, x)` with `x` the Aubert dual of `y` (Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3). It provides positive factor comparisons and the twist
comparison, and it proves the commutation clause for these positive factors together with
the co-tempered negative factors `(N s).factor`. This module derives it from the two
component statements:

- `MixedFactorComparisonStatement`: Lemma 4.4.4 (1) for one ordered pair of sides;
- `MixedComparisonStatement`: Lemma 4.4.4 (2) and the twist comparison, for arbitrary
  factor comparisons whose dualities and signs are those of the duality `J`.

## Declarations

- `MixedComparisonAssembly.mixedFactor_dual_sign`: for sides `source`, `target` and an
  Aubert row `X` at `target.key` with `source.key = X.swap.original`, the comparison
  `source.mixedFactor target X J …` has the duality `J.dual` and the sign `J.sign` at the
  group of the source factor. The duality is heterogeneously equal to `J.dual`, since the
  two groups differ by a cast.
- `MixedComparisonAssembly.negative_group`: for `N : D.Negative R J y x s z`, the negative
  factor groups of `D.E x z` and `D.E y s` agree.
- `MixedComparisonAssembly.negative_dual_sign`: `N.factor` has the duality `J.dual`
  (heterogeneously) and the sign `J.sign`.
- `MixedComparisonAssembly.of_components`: `MixedComparisonStatement` and
  `MixedFactorComparisonStatement` together imply `MixedComparisonAssemblyStatement`.

## Proof

`mixedFactor_dual_sign`. Destructure both sides and the source and target factors, so that
the side equations become equations `B.P X.swap.original = P` and `B.P target.key = Q` with
free parameters `P` and `Q`. Substitute them together with `source.key = X.swap.original`.
The transport of factor comparisons in `Side.mixedFactor` then reduces definitionally to
`X.factor J …`. Its duality is `X.swap.labels` followed by `J.dual` at the target group,
and its sign is `J.sign` at the target group composed with `X.swap.labels`, where
`X.swap.labels` is the cast along `X.swap.group_eq`. Two cast lemmas, both proved by
substituting the group equation, finish the proof:
`HEq (J.dual H (cast π)) (J.dual G π)` and `J.sign H (cast π) = J.sign G π`.

`negative_group`. The negative factor groups are those of `B.P` at the negative keys. These
keys are `(D.choice y s).neg.key = N.row.swap.original` (`N.align`) and
`(D.choice x z).neg.key`, and their groups agree by `PacketTable.Swap.group_eq`.

`negative_dual_sign` is `mixedFactor_dual_sign` applied to the fields of `N`, since
`N.factor` is by definition `(D.choice y s).neg.mixedFactor (D.choice x z).neg N.row J …`.

`of_components`. For each `s` the positive factor is the anonymous `MixedPairing.Factor`
built from `pdual s`, `J.sign`, the square of the sign, `β s`, `β s ^ 2 = 1` and the
comparison identity given by `MixedFactorComparisonStatement` at the sides
`(D.choice y s).pos` and `(D.choice x (move s)).pos`. Its duality, sign and scalar are
`pdual s`, `J.sign` and `β s` by definition. `MixedComparisonStatement`, applied to these
positive factors and the negative factors `(N s).factor`, gives the twist comparison and
the commutation clause. It needs the factor group equalities (the hypothesis `hp` for the
positive factors and `negative_group` for the negative ones) and the duality and sign
compatibilities (the hypothesis on `pdual` for the positive factors and
`negative_dual_sign` for the negative ones). Its remaining hypotheses are hypotheses of
`MixedComparisonAssemblyStatement`.
