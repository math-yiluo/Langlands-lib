# Conditional comparison by finite Fourier inversion

`twistedConditional` proves
[TwistedConditionalStatement](TwistedConditional.md).

## A compact representative from the geometric hypothesis

Fix a [measured pair](TwistedMeasuredDefect.md) and assume
`EndoscopicWeightedIdentityRegular C`.
Surjectivity of the two Haar coordinate maps converts the measured
regular identity into equality of values. Common regular orbital
forms belong to `regularGeom`, so `twistedMeasuredDefect` gives
\[
  \operatorname{eval}_p(\theta(f)-\theta^{\mathcal E}(f))
  = -\operatorname{correction}_p(f).
\]
Here the correction is the compact endoscopic value minus the compact
ordinary value. The inverse of the bottom identification takes the
difference of the two maps to `R.difference f`.

Take the compact set of stable parameters given by the support
bound for the correction. Its image under the locally constant
height is finite. For a height outside this image, the corresponding
compact component of the theta difference is zero on all common
regular forms. Indeed, at a different height the indicator vanishes,
and at the given height the correction vanishes. `twistedDetection`
on the full parameter space extends this to every regular Levi form.
The compact class criterion then reconstructs the difference from
the finite sum of the retained components.

## Vanishing and comparison

The remaining conclusions use the additional hypotheses of the
statement. For each supplied `ThetaDescent`, its restriction identity
lets us test the compact sum by the extended constant term applied
to the difference. The two descent expansions agree term by term,
using lower comparison at the nonzero coefficients.

For each specified trace, the Laurent polynomial of these components
belongs to the regular subalgebra by closure under scalar multiples
and finite sums. Apply `LinkPair.commonShift` to the `TraceDifference`
hypothesis for the capturing set just constructed. The resulting
chamber sum is zero. With the full lattice, probability Haar measure
and partition of unity, `regularChamber` identifies this sum with the
unshifted coefficient function. Its vanishing gives a zero value of
the polynomial at `point Λ 0` by Fourier inversion. This value is
precisely the trace of the compact sum, since each monomial is one.

Separation kills the compact sum, so the two bottom theta maps agree.
The measured defect formula now gives zero correction at every common
regular point. Under `OnRegular`, compare the two compact expansions
on an arbitrary regular geometric distribution. `twistedInvariant`
provides the ordinary invariant family and its compact expansion.
Theta agrees at the bottom by the preceding argument and above it
by the measured pair hypotheses. Proper row equality handles every proper term, and
the endpoint identities reduce the top term to regular comparison.
