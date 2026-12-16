# Detecting extension over the disc

`Langlands.GroupScheme.Loop.integrality` proves `IntegralityStatement`.
Injectivity of the inclusion of power series into Laurent series gives
injectivity on points by `AffinePointDescent.affineMap_injective`.

Suppose $A\to B$ is injective and a Laurent series over $A$ becomes a
power series over $B$. Take the power series of its nonnegative coefficients.
For each negative exponent, the coefficient has zero image in $B$, so it
was already zero in $A$. This proves that the chosen power series maps to
the original Laurent series. Applying
`AffinePointDescent.exists_affineMap_eq_of_square` to this coefficient
square lifts a loop whose image is integral to a disc point. The converse
is naturality of restriction. Finally two cosets with representatives $g,h$
coincide exactly when $g^{-1}h$ is integral, so reflection of integrality
implies injectivity on the quotient.
