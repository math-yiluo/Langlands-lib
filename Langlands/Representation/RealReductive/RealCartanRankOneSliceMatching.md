# Normal derivative matching on a rank-one exponential slice

Write a vector in the slice using the linear coordinates $A(z,u,v,y)$, where
$z$ lies in the common Cartan kernel. `rankOneSliceProjection` sends it to
$(z,q)$ with $q=uv+y^2$. For smooth functions $F,N$ of $(z,t)$,
`HasRankOneSliceIntegral` prescribes an integral identity on real tests
supported where $u>0$ and $q\ne0$. Its density is

$$
\begin{cases}
 F(z,\sqrt q)/\sqrt q & q>0,\\
 N(z,\sqrt{-q})/\sqrt{-q} & q<0.
\end{cases}
$$

The measure on the slice is the image of the product of central additive
Haar measure and Lebesgue measure on the remaining coordinates under the
linear model `((rankOneNullOrbitModel Z).trans A)`. The identity imposes no
condition on tests meeting the cone.

In the null chart, $v=(q-y^2)/u$, so the projection is exactly the first
product projection. `hasTestIntegralOn_of_rankOneSliceIntegral` uses
`HasTestIntegralOn.normalizedChart` to transfer the formula to a box and
`HasTestIntegralOn.of_productFiberIntegralTest` to recover it on the base
when the normalized distribution factors through integration over the
orbit coordinates. The inverse square root is locally integrable by
`locallyIntegrable_rankOneWallDensity`.

For the fixed exponential slice at a single real Cartan wall,
`eventually_rankOneWallDerivative_eq_of_exponentialSlice` assumes the
weighted quadratic eigendistribution condition and the preceding integral
identity. It concludes $\partial_tF(z,0)=\partial_tN(z,0)$ near $z=0$.
The proof takes the box and weak equation supplied by
`exists_rankOneExponentialSliceRadialFactor`, checks the radial coefficient
is nonzero using `rankOneExponentialSlicePairing_ne_zero`, and applies
`rankOneWallDerivative_eqOn_of_integral` to the descended formula.
