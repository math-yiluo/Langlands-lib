# Weil weights of powers of rational Tate Frobenius

Let \(A\) be an abelian scheme over a finite field \(k\). The endomorphism `complexRationalTateFrobeniusPow` extends the \(n\)-th power of scheme Frobenius on the rational prime Tate module along a chosen map from \(\mathbb Q_\ell\) to \(\mathbb C\). If \(\ell\) is invertible in \(k\) and \(n>0\), `rationalTateFrobenius_pow_isSemisimple_and_hasWeilEigenvalues` gives semisimplicity and shows that every eigenvalue is a Weil number of weight one for \((\# k)^n\).

Scalar extension carries the rational annihilating polynomial to a separable annihilator over \(\mathbb C\), giving semisimplicity. Evaluation on an eigenvector shows that its eigenvalue is a root of the rational polynomial. The spectral mapping theorem expresses each eigenvalue of the power as the corresponding power of an eigenvalue of Frobenius. `IsWeilNumber.pow` then gives the weight over \((\# k)^n\).
