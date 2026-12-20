# Exhausting the period of a rational class

Let $\sigma$ identify a group $A$ with a discrete subgroup $\Gamma$ of a
second countable locally compact Hausdorff group $G$ with two-sided Haar
measure. Use the quotient measure compatible with this Haar measure and
counting measure. `rationalClassPeriod` integrates the part of the rational
kernel associated to a conjugacy class in $A$ over a window in $\Gamma\backslash G$.

Take $x\in A$ with closed ambient conjugacy orbit of $\sigma(x)$ and write
$C$ for its centralizer in $G$. Assume $(\Gamma\cap C)\backslash C$ is
compact. For a continuous compactly supported test,
`tendsto_rationalClassPeriod` gives convergence of the period for $[x]$ to
`TwistedGeometricMeasures.term` for the identity automorphism. This is the
volume of $(\Gamma\cap C)\backslash C$ times the orbital integral over
$C\backslash G$, for compatible centralizer measures. The windows must be
compact and eventually contain each point along a countably generated filter.
They need not be nested.

## Derivation

`rationalClassKernel_eq_series` and `integral_rationalOrbitSeries` unfold
each integral onto $(\Gamma\cap C)\backslash G$. Closedness of the orbit
gives integrability on $C\backslash G$ by
`twistedOrbitFunction_integrable_of_isClosed`. The quotient formula in
stages, `IsCompatible.integrable_descend_iff_of_le` and
`IsCompatible.integral_descend_eq_smul_of_le`, lifts this integrability to
the unfolded space and computes the integral there using the finite volume
of the fibre. The absolute value of that lifted function dominates every
cutoff integrand. Eventual membership gives pointwise convergence, so
dominated convergence recovers the stated geometric term.
