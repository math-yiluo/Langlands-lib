# The rank-one complex spherical intertwining integral

Let \(F\) be a nonarchimedean local field, \(\pi\) its uniformizer, and
\(\mu\) an additive Haar measure on \(F\). For the adjacent transposition
\(s=(k,k+1)\), the intertwining integral uses \(\mu\) along the transvection
\(1+cE_{k,k+1}\). Left translation by an upper unipotent matrix shifts
\(c\) by its \((k,k+1)\) entry after a conjugation that leaves an upper
unipotent factor. Diagonal powers of the uniformizer rescale \(c\), with
the inverse absolute value as the measure factor. Together with right
maximal compact invariance, these rules identify the integral with a
multiple of the spherical function of `weylAction F s χ`.
The covariance formula uses Lean's Bochner integral, which takes value
zero on nonintegrable inputs. Under \(\lvert\operatorname{rootValue}(F,\chi,k,k+1)\rvert<1\),
`ComplexSpherical.intertwining_simpleReflection` reduces the integral
to the additive coordinate and `ComplexSpherical.integrable_intertwining_spherical`
gives absolute convergence in the inversion coordinates.

The Weyl translate precomposes the exponent by the permutation and
multiplies by the inversion-root modulus. `rootValue` is
\(\chi(e_i-e_j)q^{j-i}\), where \(q\) is the residue cardinality.
Taking norms commutes with the Weyl translate and sends each complex
root value to the corresponding root value of the positive norm
character.

If \(j\) is a nonnegative integer and \(c\in F^\times\) satisfies
\(\pi^j c\in\mathcal O_F^\times\), the Iwasawa exponent of
\(s^{-1}(1+cE_{k,k+1})\) is \(j(e_k-e_{k+1})\).
`iwasawaExponent_simpleReflection` recovers this from
the positive shell identity by testing the characters
\(\lambda\mapsto 2^{\lambda_i}\) in each coordinate. This is the linear
rank-one computation behind Kazhdan and Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §I.2, pp. 63–65.
