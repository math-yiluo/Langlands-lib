# Complete upper fibers of conjugated elliptic Fourier tests

Let \(F\) be a nonarchimedean local field of characteristic zero and \(A\) a finite-dimensional associative \(F\)-algebra with its module topology and Borel \(\sigma\)-algebra. The Fourier transform \(\widehat f\) of a Schwartz–Bruhat test \(f\) on \(A\) is taken with a nontrivial continuous unitary additive character of \(F\), a symmetric nondegenerate conjugation-invariant bilinear pairing on \(A\) and an additive Haar measure on \(A\). Let \(f\) be supported on the elliptic locus. Let \(e\) be a noncentral idempotent and \(y\) an element of the centralizer of \(e\) that is regular in \(A\), meaning \(y\in\) `regularSet F A`. Let \(b\) be any unit of \(A\) and fix any additive Haar measure on the upper corner \(eA(1-e)\). `ellipticFourierUpperFiber` proves that

\[
\int_{eA(1-e)}\widehat f\bigl(b(1-z)y(1+z)b^{-1}\bigr)\,dz=0 .
\]

Regularity is taken in \(A\) and not in the centralizer of \(e\): for \(A=M_2(F)\) and \(e=E_{11}\) the element \(y=0\) is regular in the diagonal centralizer, and the integrand is then constant on the whole upper corner.

Since \(y\) is regular in \(A\), the upper-corner adjoint operator \(z\mapsto yz-zy\) is invertible. The affine orbit coordinates \(z\mapsto(1-z)y(1+z)=y+[y,z]\) therefore change the additive Haar measure on the upper corner to another Haar normalization. Pull back the original test by the fixed outer conjugation. Ellipticity is invariant under conjugation, so the Fourier transform of this test has zero parabolic constant term for the new Haar measure. Fourier covariance for the invariant pairing identifies that transform with the pullback of \(\widehat f\). The zero constant term is then the desired fiber integral in the affine coordinates.

This combines the Fourier constant term in Harish-Chandra, *Admissible invariant distributions on reductive \(p\)-adic groups*, §1.5, Lemma 1.17, with regular parabolic orbit coordinates.
