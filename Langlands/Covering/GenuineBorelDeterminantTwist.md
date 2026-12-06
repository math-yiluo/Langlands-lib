# Common shifts of the Borel parameters on a cover

For fixed \(x\in\mathrm{GL}_r(\mathbb A_K)\),
`borelDeterminantTwist` is the nowhere zero entire function of \(z\)
\(\exp(z\log|\det x|_{\mathbb A_K})\).
In an Iwasawa factorization \(x=bk\), the determinant norm is one on
the standard compact subgroup, and the determinant of \(b\) is the
product of its diagonal ideles. The logarithm of the determinant
norm is therefore the sum of the logarithmic diagonal norms.
Adding \(z\) to each Borel exponent multiplies the height character
and the flat family by `borelDeterminantTwist`.

The determinant norm of a rational point is one by the product
formula. The scalar is consequently constant over the rational cosets
in `genuineEisensteinSeries`, and `tsum_mul_left` pulls it out of the
sum. In `borelIntertwiningIntegral`, the lifted rational permutation
has determinant norm one, and the column factors of the unipotent
lift project to block unipotent matrices of determinant one.
`integral_const_mul` pulls the same twist out of the integral.
The Weyl permutation commutes with the common parameter shift.
Cancelling the common nonzero factor on the two sides of the height
comparison shows that the normalized intertwining value is unchanged.

These identities apply to the defining sum and integral as Lean
functions, with the conventions of `tsum` and the Bochner integral.
They are derived from the Iwasawa height twist, the rational product
formula and the determinant-one property of upper block unipotents.
They describe the determinant direction of the flat sections and
operators in Kazhdan and Patterson, *Metaplectic forms*, §II.1,
printed pp. 108–111. The paper parametrizes the complementary
zero-sum direction.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
