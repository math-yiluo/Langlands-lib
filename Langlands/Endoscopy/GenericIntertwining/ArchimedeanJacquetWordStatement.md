# Bounds on derived inducing functionals

`JacquetWordBounds` assumes a cell for the opposite radical, a unitary
zero Levi representation, a smooth Whittaker form $ω$ and absolute
convergence of its Jacquet integral for all smooth sections on a translated
positive cone. For a word $w$ of zero Levi Lie algebra elements write
$D_w(v)=ω(dσ(w)v)$ on smooth vectors.

* Every element of the complex span of the $D_w$ is continuous in the
  smooth topology.
* An algebraic extension $η$ of $D_w$ gives a continuous functional
  $F ↦ η(F(1))$ in the smooth induction topology at every parameter.
* For each word, extension and polynomial $f$ in adjoint coefficients,
  some translated cone works for all smooth sections for absolute
  convergence with $η$ and multiplier $f(n^{-1}c.\mathrm{long})$.

These estimates arise in transferring derivatives of the determinant
moments of `JacquetMomentSpaces` to their cell densities. A derivative in
a zero Levi direction acts on the inducing form. Changing tangent
coordinates introduces adjoint coefficients, as in `indDerivative_translate`.
The cone may depend on the word and the weight. This is compatible with
`HasJacquetDensity`, which requires a density only sufficiently deep in
the cone for each family. `DerivedJacquetCone` separately requires a
single cone for the smooth Whittaker forms in the derived span.
