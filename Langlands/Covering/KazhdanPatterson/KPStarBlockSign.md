# The quadratic star sign of a block diagonal element

For \(F\) a characteristic-zero nonarchimedean local field, put
\(x=\operatorname{diag}(z_i)_i\) and \(d_i=\det z_i\). If \(n\) is
even and \(x^n\) is regular semisimple, `kpStarSign_leviEmbedding` gives
\[
 \operatorname{kpStarSign}(x)=
 \prod_i\operatorname{kpStarSign}(z_i)\prod_{i<j}(d_i,d_j)_F .
\]
This is the quadratic sign identity needed in Zou's Lemma 3.5. The
proof applies the polynomial multiplication law of `KPStarSpectralSign`.

## From matrices to spectral data

`BlockStar.spectral_matrix` adapts the diagonalization and root-sum
calculation in `KPStarSignScalarLawProof`. Diagonalize \(g^n\) over an
algebraic closure. Its diagonal entries are distinct. The conjugate of
\(g\) commutes with this diagonal matrix, hence is diagonal too, with
unit entries \(a_i\). Opposite entries at different indices would have
equal even powers. The self-sums \(2a_i\) are nonzero in characteristic
zero. Thus the characteristic polynomial is `Good` by `shift_roots`.

Its roots with multiplicity are the \(a_i\), whose product is the
determinant. The root-sum discriminant commutes with scalar extension,
is conjugation invariant and on a diagonal matrix is the product of
\(a_i+a_j\) over \(i<j\). This nonzero base-field discriminant therefore
supplies the witness required by `Spectral`, and unfolding `kpStarSign`
gives the sign equality.

## Joining the blocks

By `BaseChange.charpoly_leviEmbedding` the ambient characteristic
polynomial is the product of the block polynomials. Applied to the
power, the same identity makes each powered block polynomial a divisor
of a separable polynomial and hence separable. Apply `spectral_matrix`
to the ambient matrix and to every block. `spectral_prod` combines the
block data using goodness of the whole product, which controls sums
between different blocks. Finally `pairs_fin` identifies the determinant
pairs and `Spectral.unique` equates the two signs for this polynomial.
