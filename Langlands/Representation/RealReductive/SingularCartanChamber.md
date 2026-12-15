# Split rates of singular Cartan expansions

For a Weyl orbit of a complex Cartan form \(\nu\), a numerator may be
written as an exponential sum indexed by the Weyl group even when the
stabilizer of \(\nu\) is nontrivial. `cartanOrbitCoefficient` assigns to
\(\mu\) the sum of the coefficients with \(w\nu=\mu\). This is the
coefficient of that distinct exponential. `sum_cartanOrbitCoefficient`
regroups the sum against any function of its exponent.

`IsRealWallChamber.zero_rate` is a consequence of chamber growth and
wall matching designed for a difference of characters whose adjacent
Cartan values vanish. It assumes polynomial growth in the sense of
`HasChamberRayGrowth` and vanishing of `sliceWallDerivative` on a
nonempty open subset of each wall. It proves that every distinct
exponent with nonzero coefficient has identically zero real part on the
split subspace. It imposes no regularity hypothesis on the parameter.

First, regroup the sum and use injectivity of restriction to the real
Cartan. The ray estimate `cartanRate_nonpos_of_ray_growth` then bounds
the real split rate of each contributing exponent by zero on the closed
chamber. Next, if its rate on a wall normal is nonzero, its term in the
normal derivative must cancel with a second term of the same tangential
weight. This follows by extracting the coefficient of that weight in
the vanishing derivative. The exponents differ by a complex multiple of
the wall root, so `ReflectionRoot.eq_or_reflection_of_smul` identifies
the second exponent as the reflection of the first.

Suppose some contributing exponent has a nonzero split rate. Among
such exponents maximize the rate at a fixed interior point. A negative
value on a normal would give a reflected exponent with strictly larger
rate there and nonzero normal rate. Thus all normal values are
nonnegative. On the split subspace the trace form is positive definite.
Invariance under the reflection representative shows that pairing with
the half-coroot equals the wall form times the squared length of the
half-coroot. Hence the trace dual of the maximizing rate lies in the
closed chamber. The rate is strictly positive at that dual vector,
contradicting the ray estimate.
