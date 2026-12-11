# Rational Weil polynomials for powers of Tate Frobenius

`rationalTateFrobeniusPowWeilPolynomial` gives a monic separable polynomial over \(\mathbf Q\) annihilating the \(n\)-th power of scheme Frobenius on the rational prime Tate module of an abelian variety over a finite field \(k\). It assumes \(n>0\). Every complex root of the polynomial has Weil weight one for \(|k|^n\).

The polynomial is the minimal polynomial of the \(n\)-th power of the Frobenius generator in the rational Frobenius algebra. Reducedness of that algebra makes the minimal polynomial squarefree, and over \(\mathbf Q\) this gives separability. The rational endomorphism action transfers its annihilation relation to the Tate module.

Left multiplication by the Frobenius generator on the rational Frobenius algebra is faithful as a representation of that algebra. Cayley–Hamilton shows that the minimal polynomial of its \(n\)-th power divides the characteristic polynomial of that power. After extension to \(\mathbf C\), each root is therefore an eigenvalue of the \(n\)-th power. It is the \(n\)-th power of an eigenvalue of the original operator, which is annihilated by the Frobenius minimal polynomial. Weil's theorem for abelian varieties, as applied in `FrobeniusTateWeilPolynomial`, gives weight one for \(|k|\) for the original eigenvalue and hence weight one for \(|k|^n\) for its power.
