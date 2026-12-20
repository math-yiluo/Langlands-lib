# Passing the restriction of characters through Aubert duality

`GoodPartAubertStatement` isolates the tempered induction step used in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.1.1, pp. 119–120. It combines the first reduction of §5.2, pp. 98–99, with the packet construction of Theorem 5.4.1. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Use two [Aubert rows](../Classification/LocalAubert.md) in a single local table, with the same infinitesimal classes and duality. Each row identifies the component quotient with that of its tempered source and uses this identification to pull back the source pairing. `Assigned` means the prescribed Aubert construction agrees with the packet in the table up to reindexing the occurrences.

There are two independent implications.

* If the pairing on the tempered source of the first row is bijective, so is the pairing of its assigned packet.
* Suppose the second row results from [deleting blocks of other types](GoodPart.md). Assume `TemperedSubset` for the first tempered source and a [branching identity](../Packet/Branching.md) for the two tempered packets in the pulled-back coordinates. Its homomorphism takes every generator to the matching generator, and its induction coefficients on the packet labels are natural numbers. Then every ambient tempered occurrence comes from a unique source occurrence with nonzero induction coefficient, and this coefficient is one. Under suitable reindexings realizing the duality on labels, each such pair gives two occurrences in the assigned packets whose values agree on every pair of matching generators.

The second conclusion only requires multiplicity freedom of the ambient tempered labels. Neither tempered pairing needs to be bijective. The statement takes the weighted identity and the multiplicities as inputs. It does not identify the induced representation after taking Aubert duals.
