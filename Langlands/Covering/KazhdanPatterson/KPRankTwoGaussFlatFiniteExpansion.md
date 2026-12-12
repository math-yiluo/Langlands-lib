# Finite Whittaker expansion for the flat tensor

This is a specialization of the rank-two calculation of Kazhdan and Patterson,
*Metaplectic forms*, §II.3, pp. 129–134, to the flat deformation of an induced
Whittaker test tensor. Write \(s=\nu_0-\nu_1\), and let \(\sigma\) be the
absolute exponent of the original Gauss character. For \(\sigma+\Re s>3/2\),
`gaussFlatFiniteWhittakerCoefficient_eq_normTwist` identifies the finite
Whittaker coefficient with
\[
  [U:U_{\mathrm{mod}}]\,N(\mathfrak A)^{-1}
  \left(\prod_{v\in S}\mu_v(\mathcal O_v)\right) W^{-1} G(s).
\]
Here the index is that of `kpGaussModulusUnits S n`, the level ideal is
\(\mathfrak A\), and \(G(s)\) is `kpGaussDirichletSeriesNormTwist` for the
inverse of the tensor's genuine character. The diagonal ratio is the Gauss
argument. The input unit \(W\) represents the product at infinity of the
shifted local weights of the Weyl conjugates of the diagonal times the
absolute values of the ratio with their local multiplicities.

`gaussFlatRationalLift` pairs the rational splitting with its projection
identity for the input to `kpRankTwoFiniteWhittakerCoefficient`.

The proof first evaluates the twisted inducing character on the adelic power
coroot. Its root character gains the factor \(\|\cdot\|^{ns}\). This is the
root character attached to the norm twist of the Gauss character, so the
local identity for its Hecke extension supplies the arithmetic relation in
`ArithData`. The deformed test family and the Kubota levels give the Jacquet
factor identity on \(S\). Applying the measured finite expansion to these
data gives the formula after rewriting the series as a norm twist.

`finiteGaussExpansionConstant_ne_zero` proves that the scalar before
\(W^{-1}\) is nonzero if the product of the integer-ring masses is positive.
It uses the relative index of the rational power center and the nonvanishing
of the norm of the level ideal.
