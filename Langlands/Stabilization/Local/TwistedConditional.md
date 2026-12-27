# Conditional comparison for the measured compact maps

`TwistedConditionalStatement` specializes Mœglin–Waldspurger,
vol. 2, VIII.4.3, pp. 973–974, to the
[measured pair](TwistedMeasuredDefect.md). Its two targets correspond
to VIII.3.8 and VIII.3.9, pp. 968–969. Work over a nonarchimedean
local field of characteristic zero, with the source character, the
discriminant normalization, neutral centralizer quotient measures
and the dual Levi and ambient test Haar coordinates of the pair.
The test ranges over the entire compact invariant quotient.

## The geometric hypothesis and the compact difference

Assume VIII.4.3(1) in the form `EndoscopicWeightedIdentityRegular C`.
The ordinary and endoscopic invariant integrals agree on the geometric
distributions supported on the common regular locus, for every test.
The measured pair already includes comparison at the proper levels on
regular orbital forms and comparison of the theta maps above the bottom.
Its two bottom maps in the common coordinates are `theta` and `thetaE`.

For each test \(f\) the difference \(q=\theta(f)-\theta^{\mathcal E}(f)\)
is captured by some finite set \(s\) of heights. This means that every
regular Levi orbital value outside those heights is zero. The first
conclusion also gives the compact representative
\(\sum_{y\in s}\operatorname{component}_y(q)\). This is the order of
subtraction in VIII.4.3(2). No germ expansion or spectral estimate
is a hypothesis of this part.

## Descent and the spectral hypotheses

* `ThetaDescent` supplies a proper Levi embedding, a normalized
  constant term on compact classes, and a lower form whose pullback
  extends to the almost compact quotient. The two tested expansions
  of VIII.1.6, pp. 947–950, and VIII.3.5, pp. 964–965, have the
  same descent coefficients. Lower terms agree whenever the coefficient
  is nonzero.
* Use a full height lattice with a specified additive identification,
  a sign-stable finite root set, a chamber partition and probability
  Haar measure on the imaginary torus. For each specified elliptic form
  \(\chi\) and each capturing \(s\), use the Laurent polynomial
  \[
  \sum_{y\in s}\chi(\operatorname{component}_y(q))\,e^{\langle\lambda,e(y)\rangle}.
  \]
  Assume `LinkPair.TraceDifference` for this polynomial. This requires
  two continuations satisfying the chamber vanishing conditions of
  VIII.1.8, proposition on p. 953, and VIII.3.7, pp. 967–968, whose difference equals
  the polynomial off the specified coroot divisors.
* Assume the tested proper constant terms together with the elliptic
  forms separate compact orbital classes.

Under these additional inputs the theta maps are equal and the
compact correction vanishes at every common regular point. For the
identity of compact integrals on the full `regularGeom` space,
`OnRegular` extends the proper row comparisons and both top
identifications of the measured pair to that space. The resulting
identity compares the sum `R.link.compact` with the ordinary compact
row transported along `R.top`.
