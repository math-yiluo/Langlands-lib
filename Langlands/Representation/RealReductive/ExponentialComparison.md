# The intrinsic and ambient exponentials of a real reductive group

In the exponential charts of a Hausdorff real reductive group, `boundarylessExponential_eq_exp`
identifies the intrinsic exponential with the group exponential. The curve
$t\mapsto\exp(tX)$ has initial velocity $X$ by `hasDerivAt_toUnits_exp_smul`
and `hasMFDerivAt_of_hasDerivAt_toUnits`. Translating the derivative at zero
using the one-parameter law proves that the curve integrates the left invariant
field. Uniqueness of integral curves gives the identification at time one.
