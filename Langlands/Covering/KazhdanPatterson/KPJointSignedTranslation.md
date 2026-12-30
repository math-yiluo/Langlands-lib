# Uniform translation of the covering Jordan test

`coverArchMatrix` takes the norm-one representative of a class in the
split quotient, projects it to the ordinary group and records its
archimedean matrix. On `jordanCoverOrbit` the result agrees with the
matrix of `jordanAdeleOrbit` by the projection identity for the chosen
representative.

Assume the radial models and split scalar matching at all infinite
places, and use Haar measure on the split factor. For a signed pair,
let $U$ denote its covering test and $U_a$ the corresponding adèlic
Jordan test at $a\in K^\times$. `coverJordan_translation` supplies an
$L\ge0$ and an adèlic neighborhood of zero such that for $b$ in that
neighborhood and any $R\ge0$ bounding $\lVert b_w\rVert$ at all infinite
places,

$$
  \lVert U_a(y-b,k)-U_a(y,k)\rVert \le L R
$$

uniformly in the adèle $y$ and compact conjugator $k$. Smallness of the
finite components enters through the neighborhood of zero.

The proof first applies the units chart estimate to `smoothMixedModel`.
The finite tensor is locally constant, so descent through the product
map gives the coordinate bound on the full covering test. Its continuity
and compact support permit integration over the split factor.
`fullCoverTest_normalized` then identifies the result with the signed
pair's covering test, proving `cover_bound`.

Pulling this bound back along the continuous Jordan orbit gives a local
estimate in matrix coordinates. Compact support of the pulled back test
makes it uniform for small translations by `LocallyLipschitzIn.translation`.
The projection identity and `jordanArchMatrix_bound` give the final
constant as a product of two bounds.
