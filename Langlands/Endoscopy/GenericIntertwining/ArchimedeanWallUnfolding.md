# Opposite integration charts and an involution

This is a measure comparison for the adjointness calculation underlying the
same-Levi operators of AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151.
The intended application takes place inside a group attached to a single
wall, with the common Levi as subgroup and a Cartan involution exchanging
the two radicals.

Let \(S\) be a second countable locally compact Hausdorff group,
\(H\) a closed subgroup with two-sided Haar measure \(\nu\), and
\((X,\mu)\) a measure space. `LeviChart` asks that \(s:X\to S\) be
measurable and the image of \(\mu\otimes\nu\) under \((x,h)\mapsto h s(x)\)
be a left Haar measure \(m\) on \(S\). Let \(\theta\) be a continuous
involutive group automorphism taking \(H\) into itself.

For a measurable left \(H\)-invariant function \(f\) with values in the
extended nonnegative reals, `LeviChart.lintegral_eq` gives
\[
 \int_X f(\theta(s(x)))\,d\mu(x) = \int_X f(s(x))\,d\mu(x).
\]
Choose a measurable nonnegative function \(\rho\) with integral one on
each coset \(Hg\), using `QuotientNormalizingFunction`. Tonelli's theorem
and invariance of \(f\) identify the right side with the integral of
\(f\rho\) against \(m\). The involution preserves Haar measure on both
\(S\) and \(H\) since its positive Haar modulus squares to one. Thus
\(\rho\circ\theta\) has the same normalization and the integral of
\((f\rho)\circ\theta\) equals the left side. No scale factor occurs.

Applying the result to indicators of preimages proves equality of the
image measures for measurable invariant functions to any measurable
space. For complex functions this gives equality of the Bochner integrals
with the usual total definition. The lemma makes no integrability claim.
