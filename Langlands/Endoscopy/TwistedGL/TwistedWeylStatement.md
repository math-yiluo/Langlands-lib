# The twisted permutation of the standard GL module

This is the finite Weyl-group calculation in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3 pp. 67–69 and §3.4 pp. 69–70, opening paragraph and Lemma 3.4.1.
`TwistedWeylStatement` states this calculation for the numerical data in
`OrderedBlocks`. The file does not prove the statement.

Let $B$ be the ordered outer Levi shape, $A$ the strings, and $\sigma$
a permutation from the reversed outer blocks to the original ones satisfying
`A.Matches σ`. This means that it matches outer sizes and transports each
weight space to one of the same dimension at the opposite weight. This is
the numerical compatibility used here. It does not assert an isomorphism
of representations.

`Strings.thetaRows` reverses the order of the rows and the order inside
each row. Write $D$ for the flattened result. It equals the reverse of
the first shape. The refinement $\tau$ of $\sigma$ moves complete rows,
thereby taking $D$ to the first shape. In the indexing of the reversed
first shape the same permutation is denoted by $\rho$. The heterogeneous
equality records precisely this agreement, allowing the lengths to be
equal by a theorem. The outer label of the image of a slot is the image
by $\sigma$ of its reversed outer label. Its exponent is the negative of
the exponent at the reversed slot. The coordinate action of $\rho$ is $w$.

Write $\theta$ for conjugation by reversal on either list of slots or
coordinates. Since the refinement moves entire rows in their given order,
internal reversal intertwines the two actions. On coordinates this gives
$w\theta(w_1)=w_1w$ and thus

$$
w'=w_2^{-1}w\theta(w_2)=w_2^{-1}w_1^{-1}w\theta(w_1)\theta(w_2).
$$

For $s$ the map `secondOrder` from second to first slots, the induced
permutation $\rho'=s^{-1}\rho\theta(s)$ takes the reversed second shape
to the second shape and acts on coordinates by $w'$. The image exponents
are again the negatives of the exponents at the reversed slots. The two
lists being compared are now both decreasing in the weak sense, so every
inverted pair has equal exponents. This calculation only concerns Weyl
elements, independently of how their representatives are normalized.
