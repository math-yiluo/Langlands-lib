# Integral identities in density-normalized conjugation coordinates

`IsSmoothHaarRepresentativeOn.exists_normalizedConjugationIntegral` starts with a
conjugation-invariant distribution represented on an open set by a smooth
function $\theta$ against Haar measure. Assume that tangent conjugation has
determinant of absolute value one. Use a smooth parametrization $\varphi$
restricting to a diffeomorphism on a nonempty chart, with smooth positive right
coordinate density $\rho$ there. For any additive Haar measure on the parameter
space there is one $c>0$ such that the normalized coordinate distribution acts
by integration against $c\theta\circ\varphi$ on tests supported over the open set.

This follows from `exists_haar_restrict_eq_smul_rightCoordinateMeasure`. The
transported group test comes from $f/\rho$ and its support stays in the chart
and the open set. Hence its product with the representative is continuous
everywhere. The change of measure supplies the compensating factor $\rho$.

`orbitSliceLinearEquiv` sends $(z,t)$ to $(k(t),z)$ using a linear identification
$k$ of Euclidean space with the orbit directions. `hasTestIntegralOn_of_orbitSliceLinearEquiv`
uses the image under this map of additive Haar measure on the slice times
Lebesgue measure. Suppose product tests transport by this map and the distribution
on those tests factors through integration over $t$. On a slice patch where
the coordinate formula holds above each point and its density depends only on
$z$, the slice distribution has that same density against the chosen slice measure.

The proof pairs a slice test $f$ with a smooth orbit test $\chi$ of integral one
in the nonempty orbit domain. The support of the transported product projects
into the support of $f$. After changing variables, `integral_prod_mul` separates
the two factors. This proves `HasTestIntegralOn`, an integral identity that makes
no assertion of integrability across the complement of the patch.
