# Spherical integration from simple root balls

`BallSummation.spherical` computes the simple spherical integral for \(|z|<1\) at every group element as the translated spherical function times `factorNum / factorDen`. It assumes the Iwasawa property, `UnramifiedSimpleRootBalls`, `UnramifiedRootModuli` and `UnramifiedRadicalDecomposition`. This is a conditional calculation for both root types in Casselman, *The unramified principal series of p-adic groups I. The spherical function*, §3, Theorem 3.1 and Lemma 3.2, printed pp. 397–399.

Write \(Q=q^f\) and take \(b=1\) for a reduced direction or \(b=Q\) for a multipliable direction. For a height function \(d\) with sublevel sets of measure \(Q^m b^{2\lfloor m/2\rfloor}\), `BallSummation.integral` sets \(w=z/(Qb)\) and expands \(w^{d(x)}\) as the sum of \((1-w)w^m\) on those sets. The even and odd terms integrate respectively to
\[
 (1-w)(z^2)^j,\qquad (1-w)b^{-1}z(z^2)^j.
\]
Their norms sum absolutely and each individual term has constant value on its support, giving the summability of the integrals of the norms. Interchanging integral and series yields \((1-w)(1+b^{-1}z)/(1-z^2)\). Nonvanishing of this value also certifies integrability under the Bochner integral convention in Lean.

In `at_one` the Iwasawa decomposition in the ball hypothesis gives the valuation of the torus projection. Its quotient by the corresponding coroot power belongs to the kernel of valuation, on which the spherical character is trivial. The half modulus formula therefore gives precisely the power of \(w\) above. In the reduced case \(1+z\) cancels since \(|z|<1\). Finally `complement` writes an element as its product with the inverse of its projection followed by its projection, and uses normality of the kernel to check the conjugation condition. With the modulus identity and unimodularity this lets `hasSphericalIntegral_of_covariant` propagate the calculation from the identity to the whole group.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
