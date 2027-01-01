# Independence of the terminal sign for charted GL rows

The proof of Lemma 7.6.2 of [AGIKMS](https://arxiv.org/abs/2410.13504v3)
uses Corollary 4.5.3 on the smaller mixed parameter. Lemma 4.4.4(2)
relates the comparison of packet labels to the quotient of three signs.
`MixedKeyRows.ChartedSignStatement` is an internal question about the
GL comparison entering this argument. If we change the realizations of the
input and output in one pair of charts, does the detected scalar stay fixed?

Fix the nonarchimedean field data with continuous involution, additive
character and correspondence map. Fix a family of Arthur representations,
a table with transfers, keys of equal underlying group and a normalized
matching datum with the topology and scheme hypotheses of
[ChartedKeys](MixedChartedKeys.md). Assume a single `ChartedKeys` for
these data. In particular the source chart realizes **every** Arthur row
for the given family, and the target chart realizes every Arthur row for
the swapped family. Each realization uses the prescribed coordinate map.

The statement asserts that any two [row pairs](MixedKeyRows.md) have equal
`β`. Each pair has its own comparison of the signed Aubert complex with the
output row. The support, terminal map and detecting vector may all vary.
There is no assertion that a pair exists or that the sign has a particular
formula.

## Application to the mixed source

`MixedImageFamily.AtKeys.ofMatrixRepresentative` assumes this statement,
the charted key change statement and the [matrix ray criterion](MixedMatrixRays.md).
It retains the ordered cuts, component and label data, symmetry, measure and
parameter hypotheses of `AtKeys.ofMatrix`, including reverse comparison and
both marked implications. If there are any row pairs, it suffices to give
matrix rays for the selected transport of **one** of them. This condition
also applies when the key is unmarked.

Indeed, given any pair, take the representative and equate their signs. The
existence proposition used to choose a key change mentions the pair only
through that scalar. After substitution the two proofs of existence agree
by proof irrelevance, so the property of the chosen key change transfers
with its dependent cut data. This gives the hypothesis of `AtKeys.ofMatrix`
for every pair, vacuously when there are none. The argument does not identify
an arbitrary witness with the selected key change or supply its matrix rays.
