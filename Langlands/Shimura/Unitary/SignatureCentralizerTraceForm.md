# The trace form of a semisimple signature centralizer

`eq_zero_of_re_trace_mul_commutant` proves nondegeneracy of
\((X,Y)\mapsto \operatorname{Re}\operatorname{Tr}(XY)\) on the complex
commutant of a semisimple matrix. The eigenspaces span, so one can
choose an eigenbasis. The commutant in that basis has entries only
between equal eigenvalues. Testing an entry against the opposite
matrix unit scaled by its complex conjugate detects its norm square.
The multiplication trace is independent of the chosen eigenbasis.

For a similitude \(g\) with signature adjoint \(s\), the identity
\(s(g)=\nu(g)g^{-1}\) makes \(s\) preserve its commutant. The real trace
is invariant under \(s\). If \(X\) is skew-adjoint, pairing with the
skew-adjoint part \(Y-s(Y)\) gives twice the real trace pairing with
\(Y\). Thus the skew-adjoint commutant also has nondegenerate real
trace form.

The skew-adjoint commutant is the matrix Lie algebra of the actual
centralizer on the split-centre section. Its trace form is the
bilinear form used for the centralizer densities in the real orbital
integral statement associated with Kottwitz (1992), Lemma 3.1,
printed p. 659.
[Original article](https://doi.org/10.1007/BF02100620)

`signatureAdjoint_eq` writes the adjoint as `J * Xᴴ * J`. For a similitude `A` of nonzero multiplier `c`, `conjTranspose_mul_signature_mul_of_similitude` gives `Aᴴ * J * A = (c : ℂ) • J`.
