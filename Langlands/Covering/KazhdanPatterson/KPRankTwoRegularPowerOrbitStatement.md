# Normalized power orbits with a regular pullback

`KPRankTwoRegularPowerOrbitStatement` concerns the twist-zero rank-two cover of degree $n>0$ over a number field containing a primitive $n$-th root of unity. Fix a continuous homomorphic lift $z$ of the split scalar section whose split coordinates are $(t,1)$. The parameter measure is any Haar measure on the positive scalar group. The finite factors $f,u$ satisfy `kpJointFiniteData`, including the finite orbital identities, coefficient covariance and almost everywhere unit normalization. The covering kernel $k$ on products of pure archimedean and finite inputs is the product of $b$ and the finite covering tensor for $u$.

Use the regular power pullback of $b$ for the ordinary infinite input, with the ordinary finite factors $f$. The ordinary split average has divisor one and the covering split average of $k$ has divisor $n$. The assertion first gives `kpJointFactoredPair` for these averages on norm-one representatives. The ordinary infinite block is the split average of the pullback, and the covering infinite block on a tuple $y$ is

$$
  \int b\bigl(z(t^n)\,\mathrm{kpArchAssembly}(y)\bigr)\,d\alpha(t).
$$

For every rational $x$ with regular semisimple $x^n$ there is a star family such that `JointPowerComparison` holds for all finite selections containing some finite set. This includes the factorizations on the root orbit and the agreement of Weyl-weighted orbital factors for the infinite block and the selected finite places, with the invariant measures specified by `JointOrbitComparison`. It makes no global trace or analytic convergence assertion.

This internal consequence of `KPArchRegularSplitStatement` and `jointPowerComparison_of_factored` uses the Haar power substitution in `kpSplitIntegral_eq_pow` to convert the covering split average to the indicated infinite block. The finite factors stay fixed under the lifted positive scalars.
