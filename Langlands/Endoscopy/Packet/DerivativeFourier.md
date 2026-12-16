# Extracting the individual derivative coefficients

The input `PairedPacket.WeightedIdentity` is the form of the identity on pp. 174–175 of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, proof of Theorem C.4.3](https://arxiv.org/abs/2410.13504v3) after the factors from Corollary C.4.2 have been evaluated. For a homomorphism $q:B\to C$, two packets with pairings $p_i$ and $p'_j$, and vectors in a complex vector space, the hypothesis is

$$\sum_i p_i(b)D_i=\sum_j p'_j(qb)T_j\qquad(b\in B).$$

In the application the vectors represent the derivatives and the members of the smaller packet. The hypothesis must hold for every component group element. Establishing this from endoscopic transfer, including the disconnected support conditions of Proposition C.4.1, is separate.

For finite $B$, `WeightedIdentity.coefficients` equates the sum of all $D_i$ of any specified character with the sum of all $T_j$ of that pulled-back character. Multiply by $\chi(-b)$, sum over $b$, interchange the finite sums, and apply the character sum formula to each difference of characters. Cancel $|B|$ in the complex vector space. No separation of occurrences is used here.

If the first pairing is injective then a character that does not descend gives zero. If both pairings are injective and $q$ is surjective then a matching pair gives $D_i=T_j$, since pullback preserves injectivity. When the smaller pairing is bijective and every $T_j$ is nonzero, `nonzero_iff` identifies nonvanishing with descent. These assumptions concern the parametrization by characters and are independent of injectivity of the labels in a general paired packet.
