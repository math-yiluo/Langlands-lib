# Triangularity from successive highest derivatives

`localFieldSegmentMonomialTriangularity` proves the published
`LocalFieldSegmentMonomialTriangularityStatement` for every nonarchimedean
local field package. The proof constructs a natural-number weight in
every rank and uses its strict order as the well-founded relation in the
positive-rank statement. This is the multiplicity-one triangularity
from Theorem 7.1 and §7.2, printed p. 192, used in Corollary 7.5.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

For an irreducible class \(c\) in rank \(n>0\), choose a representative
and an irreducible subrepresentation \(D\) of its highest derivative,
of order \(k>0\). Its weight is \(k\,n! + w_{n-k}([D])\). The induction
bounds \(w_j\) by \((j+1)!\) strictly in every rank \(j\), so the second
term is less than \(n!\). In rank zero the empty segment product is a
line and the weight is zero. The initial embedding
`segmentSocleProductEmbedding` and the single-segment formula
`segmentSocleDerivative` give finite length of the derivatives through
`segmentDerivative_preservesFiniteLength`.

The results `segmentSocleProductHomogeneity` and
`segmentSocleProductHighestDerivative` give the same order \(k\) for the
distinguished socle and the product. The order-\(k\) derivative is the
ordered product of the truncated segments. Derivative exactness
embeds the selected simple of the distinguished socle into that product,
where `orderedSegmentProductSocle` identifies it as the strong socle.
The smaller-rank induction gives its coefficient one and strict
inequalities for the remaining constituents.

The socle embedding gives a positive coefficient in the original product.
The bound `SmoothRep.sum_factorMap_coefficient_le_exactImage` on a
singleton forces that coefficient to be one. On a two-element set it
excludes a second class of order
\(k\) whose selected derivative simple is isomorphic to the distinguished
one. All other classes of order \(k\) have a strictly smaller weight by
the induction. Constituents with a different highest derivative order
have order less than \(k\), since all higher derivatives of the product
vanish. Finally, `multisegmentSocleExhaustion` supplies an ordered product
with the prescribed strong socle for each class.
