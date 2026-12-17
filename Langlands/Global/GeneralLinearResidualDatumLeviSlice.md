# Normalized standard Levi slices in matrix coordinates

For a standard block parabolic $P$ with Levi $M$, `datumLeviSlice` at $g$
is the function of $m\in M(\mathbb A)$ given by
$\delta_P(m)^{-1/2}\varphi(mg)$, using the parameter power on scheme points.
The base point $g$ can be arbitrary. This matters for the values of a
section inside an intertwining integral.

`datumHalfModulus` identifies the positive scheme half-modulus with the
matrix `leviHalfCharacter` on all points, as follows.

* On the canonical split subgroup, `map_mem_canonicalSubgroup` transports the
  point to the block Levi scheme, where `exists_matrixLeviPoint_eq_positiveScalar`
  makes each block scalar. Transport the parameter by `parameterPower_levi_iso`
  and apply `AdelicBlockScalarModulus.parameterPower_halfModulus_of_blockScalar`.
  The block coordinates agree by `matrixLeviPoint_leviIso`.
* On the norm-one subgroup `parameterPower_map_of_mem_normOne` gives one.
  Each block determinant has norm one by
  `mem_normOneSubgroup_iff_blockDeterminantNorm`, so the pairwise formula for
  `leviCharacter` gives one and so does its positive square root.
* `exists_canonicalSubgroup_mul_projection` decomposes any Levi point into
  these two factors. Both expressions are multiplicative.

Consequently `datumLeviSlice_eq` rewrites the normalized slice entirely in
matrix coordinates. For a section of a cuspidal datum, vary one of the Levi
blocks and keep the others fixed. Then
`datumLeviSlice_mem_translatedCoefficientSpan` puts this function in the
span of right translates of coefficients of that block. Indeed, Iwasawa
decomposition of $g$ and `leviHalfCharacter_inv_mul_apply` reduce it to a
constant times a right translate of a normalized compact slice. Such a slice
is a sum of products by the section hypothesis. In a product all factors
except the active one are constant, and the active one is a right translate
of a coefficient.
