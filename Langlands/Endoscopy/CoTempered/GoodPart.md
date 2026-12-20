# Good blocks and marked summands

This is the component and occurrence part of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.1.1, pp. 119–120. See also §§1.5–1.6, pp. 19–23 and §1.10, pp. 29–32. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Deletion

Use a single [local packet table](../Classification/LocalPackets.md) $B$. Its catalog records block classes, including the conjugate-dual operation. `DeletesBad B x y` says that the good-type tests agree for every block and that the multiset at $x$ is that at $y$ plus a multiset of other types. This formulation permits partial deletion. For two occurrences, `SamePairing` means that the character values agree for **every** pair of good indices having the same block class. The characters use the full quotient, without the Arthur shift. Equal copies give the same generator there.

The first part of `GoodPartStatement` asks for the following consequences of deletion.

* The standard degree at $y$ is at most that at $x$.
* There is an additive equivalence from the full component quotient at $y$ to that at $x$ carrying each good generator to every corresponding generator.
* If the pairing at $y$ is a bijection from occurrences to characters, then for every occurrence at $x$ a unique occurrence at $y$ has the same pairing.

These are derived statements. Filtering by good type preserves the entire good multiset, with multiplicities. An identification of copies thus respects both the equal-block relations and the central relation. Pulling back the character along the resulting equivalence explains the occurrence assertion.

## One GL factor

`GoodPart p q` compares two [presentations](../Classification/LocalIntertwining.md) with one and the same GL block. The inducing classical parameter of $q$ has as its full multiset the good occurrences of the inducing classical parameter of $p$. All four good-type tests are required to agree. Both presentations still include the GL block and its conjugate dual in the ambient parameter, even when that block has the other type.

The second part asks that the new inducing parameter have empty bad half and that `DeletesBad` hold both for inducing keys and for ambient keys. Given splittings with the restriction of the character as in `Operators.Realizes` for both presentations, and bijectivity of the smaller ambient pairing, each marked summand of the first induction has a unique counterpart in the second, agreeing on the ambient and inducing pairings. Indeed one can recover the summand index from the ambient occurrence by the inverse of `InductionData.matchOcc`. Restriction to the retained generators then recovers the inducing character. This uses the actual split inductions indexed by the table, with a separate list of summands for every inducing occurrence.

This file states the comparison for supplied presentations. It does not assert existence of the smaller parabolic, bijectivity of its pairing or the splitting hypotheses. The split even degree-two endpoint with residual degree zero and a one-dimensional GL block is excluded by `Presentation.boundary`. Recognizing the highly non-tempered summand, identifying its tempered residual member and comparing gamma factors are separate mathematical steps.
