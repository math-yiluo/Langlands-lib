# Determinant on the Harris CM section

`sectionDeterminant` multiplies the determinants of the geometric point matrices over the embeddings chosen by a section. For the Harris section these are precisely the factors over the selected embedding of the imaginary quadratic field.

`HasVirtualCocharacter.sectionDeterminant_valuation` derives the valuation of this product from the integral coboundary in `HasVirtualCocharacter` when $[E : \mathbb Q]n$ is even. The exponent of $p$ is the sum of the Hodge multiplicities on the section plus $2z$ for an integer $z$. If Frobenius fixes the selected embedding, $z=0$.

Indeed, the underlying real permutation preserves the sum of the auxiliary function $d$ on the section. By `harrisCM_frobeniusCrosses_eq_false`, Frobenius either preserves the section or crosses to the conjugate at every factor. In the latter case the pair relation for $d$ gives a total coboundary of $[E : \mathbb Q]nm-2\sum_\tau d(\Phi\tau)$. This is even by hypothesis. Induction on finite sets then multiplies the valuation identities, using nonvanishing of $p$ for addition of integer exponents.
