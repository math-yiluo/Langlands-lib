# From component evaluations to Jacquet diagrams

`starDistributionTable` proves `StarDistributionTableStatement`, the packet table specialization of the distributional criterion behind the ordinary diagram and induction in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, pp. 170–174](https://arxiv.org/abs/2410.13504v3). It keeps the universe parameters `t v k i g r o a w u z` of the statement. The proof turns each table factor of the closed collection into a `StarJacquetFactor` and each required split into a `StarDistributionFactors.Transfer`. It then applies `StarDistributionFactorsStatement`. The auxiliary lemmas below are private to the module.

## Component tests and separation

* `pieces`. At every group of the table the identity component is open and closed, so the component function is locally constant. Multiplying a Schwartz–Bruhat function by the indicator of either component gives a Schwartz–Bruhat function. A character evaluation is additive in the test. Together these give `ComponentTests` at every group.
* `separates`. A formal character on the table whose evaluations on all `Tests B` vanish is zero. At a group `H`, the first part of `LocalIndependenceStatement` gives linearly independent characters. So the restriction of the formal character to `H` vanishes once its realization vanishes on every test. At a full even orthogonal group each test splits into two component pieces, each a `Piece`, and the realization is the sum of the two values. At any other group every test is a `Piece`.

## The endpoint formula

* `connected`. If the Arthur element of a key is zero, the normalized connected evaluation of the packet sum `vec B x` equals `connectedValue` of the packet.
* `value`. The component index times the shifted distribution is the realization of the weighted packet vector `packetVector (mkQ s)`.
* `expand`. A finite expansion of every irreducible character on a test extends linearly to every realization.
* `formula`. Assume `Matched`, `Endpoints` and ECR2 at the key. Then on a supported `Piece` the pairing equals the component index times the shifted distribution. Expand the test and apply ECR2 to each matched tensor. Then use `connected` at the two factor keys: it identifies the normalized connected evaluations of the endpoint vectors with the connected values of the factor packets.

## The starting pair: off-rank and opposite-component vanishing

`source` proves that on every test the starting pairing equals the evaluation of the weighted packet vector included at the rank of the starting group. There are three cases.

* *Off the starting rank.* The first clause of `Concentration` makes the pairing zero. By `off_group`, a test at a group `H` evaluates to zero on any vector included at another group `G ≠ H`.
* *On the starting rank, supported test.* `project_rank` removes the inclusion, and `formula` with `value` gives the identity.
* *On the starting rank, unsupported test.* Every test is supported unless the group is full even orthogonal, so the group is full even orthogonal. The `Piece` hypothesis puts the test on a single component `d`. Since the test is not supported, `d ≠ det s`, so `d = det s + 1` in `ZMod 2`. The pairing vanishes by the second clause of `Concentration`. The realization of the weighted packet vector vanishes by the `vanish` field of the determinant action.

## The final pair

By `piece_of_support`, a supported test at a full even orthogonal group lies on the component of `det s`, so it is a `Piece`. Therefore `formula` applies at every supported test at the final key, for any vector whose evaluations agree with the final pairing. This is the `target` field of `Transfer`.

## The range data, transfers and recursion

* `rangeData`. Consider a tempered key whose degree is within the bound. Component temperedness gives a zero Arthur element, ECR2 and multiplicity one. `StarTablePairings` gives the pairing bijection. The second part of `LocalIndependenceStatement` gives independence. In the even orthogonal case the hypothesis `EvenAction` gives a determinant twist with an action, and `PacketTable.splitComponentTests` gives the component tests.
* `readFactor` reads a table factor as a `StarJacquetFactor`. The target pairing bijection supplies the index, and multiplicity one at the target is the `simple` field.
* `transfer` builds a `Transfer` from a `Split`. Both copy counts are taken from the split. The tests are `ULift (Tests B)` in universe `max (r+1) g v`, with the lifted evaluations and pairing. `separates` gives separation. The descent identity of the split, reindexed through the lift, gives `descent`. `source` gives the starting values, and `formula` gives the final test formula.
* *Step.* Take a factor of order above one. `Closed` gives the cuspidal partner. The source key gives multiplicity one and the injective pairing, and the target key gives independence. By `kind_of_family`, keys in the same family have the same kind. So in the even orthogonal case `StarJacquetTwistStatement` applies to the two determinant actions, with the sign conditions, the actual Jacquet operators and the regular Haar measures at both keys. It gives the twist comparison. The one-negative splits in `Closed`, with `transfer`, give the `split` field.

## Propagation of the degree bound and the outer splits

* `StarTableData.degree_le` in `StarJacquetTableProof` shows that the degree of the shortened key is at most the degree of the source key. With no bad part, `StarTableData.degree_sum` writes each degree as the sum of the block dimensions. Let `f` be the injection of `C.row` from the blocks of the shortened key to the blocks of the source key, and let `(ρ', ℓ)` be the label of the source block `f j`. The block `f j` has dimension `dim ρ' · ℓ`. The block `j` has dimension `dim ρ' · ℓ'`, where `ℓ'` is the length of the shortened label. Shortening replaces `(ρ,d)` by `(ρ,d−2)` and fixes every other label, so `ℓ' ≤ ℓ`. Since `f` is injective, the sum over the blocks of the shortened key is at most the sum over all source blocks. Hence the shortened key lies in the bounded range, and `rangeData` applies there.
* `count_eq` shows that the multiplicity of `(ρ,d)` in the source parameter is the number of selected copies. This identifies the order in `TableShortening.matrix` with the coefficient in `StarDistributionFactorsStatement`.

Finally `StarDistributionFactorsStatement` is applied to the descent statement, the derivative bound and the split derivative statement. Its collection is the image of the closed set under `readFactor`, and its step hypothesis is the Step above. The outer split of `Row` for each vector supplies the transfer. The result is a single recursive set of scalar data with Jacquet diagrams for every vector of the row.
