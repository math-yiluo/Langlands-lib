# Parity of joint multiplicities from supported tests

A mark is a pair consisting of a representation label and a character of the full component quotient. Write $n_P(m)$ for `copies P m`, the number of occurrences of that mark in a paired packet. The following criterion is a consequence of [packet determination](PacketDeterminationProof.md) and the [determinant twist formula](ResidualDeterminant.md). It uses the component and character conventions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Remark 1.6.2 and §1.10](https://arxiv.org/abs/2410.13504v3).

Fix the proposed packet $L$ at a key, a spectral determinant twist $t$, and a determinant $D$ vanishing on the central relation. Denote by $L^t$ the packet obtained by twisting the labels and multiplying each pairing by the character induced by $(-1)^D$. A `SupportedReference` is a packet $Q$ with the following two distribution identities for each sign $s$.

* On tests supported on component $D(s)$, the values for $Q$ and $L$ coincide.
* On tests supported on component $D(s)+1$, the value for $Q$ vanishes.

Suppose tests split into their two components at the level of character values. On the first component $L^t$ contributes the same value as $L$. On the other it contributes the negative. Thus the disjoint unions $L\sqcup L^t$ and $Q\sqcup Q$ have equal distributions on all tests (`doubled`). Passing to formal characters removes the Arthur shift. Extracting each character coefficient at its label and summing over each disjoint union yields `mark_parity`,

$$n_L(m)+n_{L^t}(m)=2n_Q(m).$$

`BalancedMarks` requires that the two counts on the left differ by at most one for every mark. This holds, for example, if the mark of $L$ is injective, since twisting preserves injectivity. Parity then forces each count to equal $n_Q(m)$. In `packetMatches`, equivalences between the finite fibres assemble to a bijection respecting both labels and pairings. Consequently `detSupport` gives opposite-component vanishing for $L$ in the even orthogonal case. No simplicity assumption on the marks of $Q$ is used. The criterion leaves the construction of $Q$ and the balance bound to the application.
