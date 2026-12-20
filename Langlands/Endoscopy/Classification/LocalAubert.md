# Aubert packets in a fixed local table

The construction in AGIKMS §5.1 starts from a tempered packet. For the exchanged parameter it retains the occurrences, takes their Aubert duals and corrects each character by a sign. This module combines `PacketTable.Swap` with `GoodFamily.coTemperedPacket` to carry out that construction before imposing the character identities.

## Parameters and labels

Fix a table `B` for a coefficient field tag and a bound $n$ on the standard degree. `B.AubertFamily n` gives common infinitesimal data `R`, representation data `J` and a row `X` at every co-tempered key $x$ of degree at most $n$ in that table. The keys include the smaller groups used as endoscopic factors. For an actual realization the following comparisons are required.

* `InfinitesimalData` assigns each block its multiset of infinitesimal constituents. `dual` models ordinary or conjugate duality. Each admissible self-dual twist must permute the classes by an equivalence commuting with duality. `beta M` is $(-1)^{r(M)}$, where `pairCount` computes $r$ on the multiset including all repetitions. The interpretation as the twisted GL sign for the tempered source uses Proposition 4.1.3 and invariance of the infinitesimal multiset under exchange. The interface alone does not make this identification.
* `AubertRow.swap` supplies a tempered source and the equality of its swapped class with the target. Its quotient equivalence must implement exchange on the blocks. `swap.old` transports the old labels to the target group and pulls back the old characters to its quotient. `weights` gives the strings on the good target blocks. The two comparisons `good` and `bad` respectively identify their classes and the duals of the paired part. Equal block classes have equal multisets by `iso`.
* `Duality` supplies an injective map of admissible irreducible classes and a sign on each group. Its virtual character may use the representative to select the component. The intended map is Aubert duality, with the sign of the split center rank for a minimal Jacquet Levi on the identity component. `Virtual` asks for the signed character of the dual on the allowed tests. For the even orthogonal group these are tests on the identity component inside $A^+$ and on the other component outside $A^+$. Neither a sign nor a virtual character is determined by the bare data type.

`X.packet J` uses the original occurrence type with the relabeled classes and multiplies the old pairing by `overlapCharacter` on the full quotient. `Assigned` asks that this be the table packet up to an occurrence equivalence preserving labels and characters. This compatibility with an existing table is a separate input. `Prescribed` spells out the desired representative formula using the ratio of the three signs on the whole multiset and its untwisted positive and negative parts. The right side uses the old character pulled back to the target. Its equality to the table character on the quotient gives descent.

## Inputs for the two comparisons

`Star` is the equation of Proposition 5.1.2 in the exchanged presentation. Together with `Virtual` it permits `AubertRow.data` to form the `ECR.AubertData` used in the finite calculation. Write $P=B.P(x)$ and let $q_P$ be its full quotient map. `AubertRow.sum` is

$$A_x(s,f)=[G:G^\circ]^{-1}\sum_j\langle q_P(s),j\rangle_{\rm old}\,\Theta_{D_{G^\bullet}(\pi_j)}(f).$$

Here the index denotes the family convention `Kind.index`. It is two for every even orthogonal row, including the zero-dimensional row. To use actual subgroup indices with the trivial endpoint one must change matching coordinates as in `Classification.LocalIndex`.

* `Principal` transfers $A_x(0,-)$ to a specified virtual twisted GL distribution $T$. `Normalized` equates the twisted trace in the local table to $\beta(P) T$. The same tests, Haar measure, extension and principal embedding as in the table enter these comparisons.
* `Closed` requires that both selected twisted factors lie within the domain of `source`. `sideSum` transports a connected test to the corresponding key along `Side.eq`. `Endoscopic` transfers $A_x(s,-)$ to the product of those two virtual sums at zero. The first test belongs to the positive factor and the second to the negative factor. The choices of characters, embedding and tensor matching are precisely `D.choice x s` and `D.E x s`. Each factor uses its own index.

These definitions describe the calculations needed from transfer and duality. They do not establish existence of the representation data, matching, or the equalities of virtual distributions.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.5–1.6, pp. 19–23, §4.1, Lemma 4.1.2 and Proposition 4.1.3, pp. 80–81, §4.4, the proof of Lemma 4.4.4(2), p. 90 for the choice of component, §5.1, pp. 97–98 and Theorem 5.4.1, pp. 102–103.
