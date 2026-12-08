# Iwahori rotation on principal-series coordinates

Let \(I\) be the standard Iwahori in \(\mathrm{GL}_{m+1}(F)\).
Let \(\zeta\) be the matrix with ones on the superdiagonal and the
uniformizer \(\varpi\) in the lower left corner, and let \(\tau\) add
one cyclically to the coordinate indices. For \(r\in\{0,\ldots,m\}\),
write \(D_r\) for the diagonal matrix with \(\varpi\) at \(r\) and ones
elsewhere. In inverse permutation coordinates,
\[
 \dot w^{-1}\zeta = D_{w^{-1}(m)}\,\dot{(\tau w)}^{-1}.
\]
The Lean proof writes the rotation as \(D_m\dot\tau^{-1}\) and moves
its diagonal factor past the inverse permutation matrix.

The test on \(\zeta I\) is the left translate of the normalized
Iwahori indicator. The latter fixes each \(I\)-fixed vector, so the
integrated rotation test acts there by \(\rho(\zeta)\). For a scalar
Borel character \(\chi\), left covariance gives the factor
\(\chi(D_{w^{-1}(m)})\) times the coordinate at \(\tau w\).
In the normalized unramified principal series with parameters \(z_r\),
`value_normalizedPrincipalSeriesRotationTest` gives the explicit value
\[
  \bigl(\sqrt q\bigr)^{2r-m} z_r\,x(\tau w),
  \qquad r=w^{-1}(m).
\]
Only coordinate \(r\) contributes to the exponent of the half modulus
and to the inducing character.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, IV.1, the rotation
and its normalized coset test (printed p. 862), and V.4, inverse
restriction coordinates (printed pp. 868–869).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
