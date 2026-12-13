# The signed Weyl denominator through compact Cartan walls

For an elliptic Cartan, `realRootSign_eq_one_of_isEllipticCartan` proves
that the real-root sign is identically one. By
`isImaginaryCartanRoot_of_isEllipticCartan` every root has zero real
part on the Cartan algebra. A real root would also have zero imaginary
part and would therefore be the zero functional, contrary to the root
definition. The product defining the sign is empty.

For a group with connected real points and a positive system \(P\),
`contDiffAt_sign_mul_weylDenominator` proves smoothness at the origin of
the signed denominator in the lifted exponential chart based at any
\((t,z)\) of the ρ-cover. Write \(Y\) also for the image of the chart
variable under `cartanZeroToCartan`. From `rhoCoverExpOfRoots` and
`cartanRootCharacter_cartanZeroExp`, the expression in this chart is

\[
 z\exp(\rho(Y))\prod_{\alpha\in P}
 \left(1-(\xi_\alpha(t)\exp(\alpha(Y)))^{-1}\right).
\]

The exponents are real-linear and continuous in finite dimension. Each
inverse has nonzero argument since the character takes values in the
units and the exponential never vanishes. The differences may vanish
on walls without affecting smoothness of the product.

This calculation uses the normalization of `InvariantIntegral`, following
Knapp, *Representation Theory of Semisimple Groups* (1986), §X.3,
printed p. 349, with the half-sum factor supplied by the cover coordinate.
It treats the multiplier in the smooth extension problem modeled on
Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs* (1994),
§3.2, condition I2 and its application to orbital integrals, printed
pp. 579–580. Smoothness of the orbital integral itself requires a
separate argument.
