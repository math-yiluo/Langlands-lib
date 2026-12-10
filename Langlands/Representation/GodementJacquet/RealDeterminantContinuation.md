# Entire normalization of the real determinant distribution

Let \(n>0\), let \(dX\) be an additive Haar measure on \(M_n(\mathbf R)\), and let \(e\) be either \(0\) or \(1\). For any Schwartz test \(\Phi\), `realDeterminantContinuation` gives an entire function of \(z\) agreeing on \(\operatorname{Re}z>0\) with

\[
\left(\prod_{j=1}^n \Gamma_{\mathbf R}(z+j+e)^{-1}\right)
\int_{M_n(\mathbf R)} \Phi(X)\operatorname{sgn}(\det X)^e|\det X|^z\,dX .
\]

`realDeterminantWeight` assigns zero to the weight on singular matrices. The integral is absolutely convergent on the stated half-plane.

The sign of the determinant to the power \(e\) is a vector of the real Borel principal series with sign \(e\) and exponent \(j-(n-1)/2\) at each position \(0\le j<n\). The exponents cancel the square root of the modulus of the Borel subgroup. The vector has norm one at every group element. Its real matrix theta identity and `mellinPairPowerNormalizedGrowth` give the entire normalized integral on the invertible matrices. The rank shift \(s=z+(n+1)/2\) makes the torus factors \(\Gamma_{\mathbf R}(z+j+1+e)\) at the same positions and gives the required convergence range for \(z\).

The Haar measure on the invertible matrices has density \(|\det X|^{-n}\) relative to \(dX\). The factor \(|\det X|^n\) in the matrix zeta kernel cancels this density. The weight vanishes at singular matrices, so both convergence and the integral identity transfer to the additive matrix space.

The consecutive Gamma factors are the real case of the determinant distribution in Lemma 1.2(a) of G. I. Olshanskii, *Intertwining Operators and Complementary Series in the Class of Representations Induced from Parabolic Subgroups of the General Linear Group over a Locally Compact Division Algebra*, Math. USSR-Sb. 22 (1974). The Lean proof derives the Schwartz-test statement via the real matrix theta identity.
