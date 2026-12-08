# Vandermonde conjugation of the quadratic matrix radial operator

Let \(a_1,\ldots,a_n\) belong to a commutative algebra in which each \(a_i-a_j\) with \(i\ne j\) is a unit. Let \(D_i\) be derivations with \(D_i(a_j)=\mathbf{1}_{i=j}a_j\). Write \(\delta=\det(a_i^{j-1})_{i,j=1}^n\). The radial operator in `matrixRadialQuadratic` is

\[
L f = \sum_i D_i^2 f +
 \sum_{i\ne j} \frac{a_i}{a_i-a_j}(D_i f-D_j f).
\]

`MatrixRadialVandermondeStatement` gives \(Q(\delta f)=\delta(L f+c f)\), where \(Q=\sum_i(D_i^2-(n-1)D_i)\) and \(c=\sum_{m=0}^{n-1}(m^2-(n-1)m)\). The derivations act as Euler derivatives on the designated elements \(a_j\). No commutation of derivations is needed for the quadratic identity.

The proof differentiates the Vandermonde product to obtain \(D_i\delta=\delta\sum_{j\ne i}a_i/(a_i-a_j)\). The determinant expansion gives \(Q\delta=c\delta\), since every term has exponents \(0,\ldots,n-1\) in some order. Regrouping the ordered corrections uses \(\frac{a_i}{a_i-a_j}+\frac{a_j}{a_j-a_i}=1\). These identities determine the terms in the second-order Leibniz rule for \(Q(\delta f)\).
