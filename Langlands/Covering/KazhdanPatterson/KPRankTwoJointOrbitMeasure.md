# Common local measures for factored orbital integrals

For a regular semisimple rational matrix $x$ and a finite family of distinct places, `jointOrbitMeasure` gives `JointOrbitMeasureAt` for the local matrices obtained by base change. Fix the global orbital measure on the quotient of the determinant norm-one group by the centralizer of $x$ as part of `TwistedGeometricMeasures`. There is a family of regular, right invariant, sigma-finite measures $\nu_i$ on the selected local centralizer quotients with the following property.

Suppose $\psi$ is a function of an adelic matrix depending only on its components outside the selected places. There is a scalar $c$ such that, whenever
$$F([g^1])= f(([g_i])_i)\,\psi(g^{-1}xg)$$
for every adelic conjugator $g$, one has
$$\int F = \left(\int f\,d\prod_i\nu_i\right)c.$$
Here $g^1$ is the norm-one part in `kpTraceNormSplit`. The scalar is common to all choices of $f$ and $F$ with the specified complementary factor. The identity uses Lean's integral convention and makes no separate assertion of integrability.

The proof uses the measure construction of `kpJointOrbitProducts.integral_eq` in `KPJointAdelicOrbit`. The local centralizers are commutative by regularity, so their Haar measures are right invariant. Compatible local quotient measures and the given global measures enter `kpJointSplitOrbit`, which removes the positive scalar coordinate and applies the orbital product formula. In the complementary quotient integrate the orbit function obtained from the restriction of $\psi$ to the complementary group. Its value on the conjugator agrees with $\psi(g^{-1}xg)$ because the splitting preserves every unselected component. This gives the common scalar and leaves the selected function arbitrary, allowing a weight to vary at one place.
