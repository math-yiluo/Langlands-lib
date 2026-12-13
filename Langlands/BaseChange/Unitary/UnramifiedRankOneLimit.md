# The simple normalizing factor and evaluation at one

Keys (1982), §2, printed p. 398, normalizes by the spherical scalar. In the
simple case the inversion set is a singleton. `RootData.tendsto_inv_simple_c`
uses the reciprocal of the factor in `RootData.rankOneC` and continuity of
character values along the specified real deformation. The calculation is
valid for the totalized division of Lean, including at the zeros of the
original denominator.

At a unitary character the parameter has norm one. The residue degree is
positive, so the coefficients of the linear terms in the numerator factors
have norm strictly below one. These factors stay nonzero at the limit. The
reciprocal thus vanishes exactly when the original denominator vanishes.
This gives the test on printed p. 399 of Keys, with a single value in the
reduced case and both square roots of one in the multipliable case.

For a vector vanishing at one, `eval_simple_normalized` applies the finite
expansion of `UnramifiedSimpleCellIntegral` to the vector and its deformations
with fixed level values. Continuity of each term and uniqueness of the
normalizing limit identify the evaluation of the operator at one with the
original integral times the limiting reciprocal.

`scalar_of_eval_kernel` uses linearity to show that evaluation after a
kernel-preserving operator is a multiple of evaluation. If evaluation
vanishes identically, zero is a possible multiple. Otherwise compare every
vector to one with nonzero evaluation. Commutation with right translations
gives the same multiple at all points, hence equality of operators.
