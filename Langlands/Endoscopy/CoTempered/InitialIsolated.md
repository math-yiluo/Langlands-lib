# The two constituents at an isolated class

Suppose that $(b,1)$ is absent from the parameter of a tempered member $t$.
Let $I$ be induction by the self-dual cuspidal class and $F$ the corresponding
Jacquet operator at exponent zero. Assume the one-line rules of
[`UnitaryLine`](../ECR/UnitaryLine.md) for the pair $2[(b,1)]$ with coefficient two.

`InitialPairPacket` records the packet comparison for this induction.
The enlarged family has the old indices and two new isomorphic blocks,
distinct from the old ones. Isomorphic old indices in the enlarged family
were isomorphic originally. The map on component quotients preserves the old
generators. The small packet contains $t$ and has injective pairing.
The large packet has distinct labels and bijective pairing. Its occurrences
are identified with tempered members having parameter $\phi(t)+2[(b,1)]$,
and their value at $(b,1)$ is the pairing at the first new generator.
The weighted identity `PairedPacket.Branching` uses the complexification
of the natural-number multiplicities of $I$.

`InitialIsolatedStatement` asserts the splitting `InitialIsolatedSplit` of
[`InitialUnitary`](InitialUnitary.md) and the equality $F[\sigma]=[t]$ for
every constituent $\sigma$ of $I[t]$. In particular $I[t]$ consists of two
summands with opposite values at $(b,1)$. The statement is conditional on
having the packet and Jacquet data at $t$. It does not assume the alternating
Aubert identity or assert that these data exist across unrelated classical
families.

This is a derived step in the isolated case of the argument of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Lemma 7.2.2(2)–(3), pp. 122–124. It combines the character extension
calculation `GoodFamily.twoChoiceBranching` with Fourier inversion for the
induction identity and the exponent-zero Jacquet rule.
