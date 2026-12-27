# Height coefficients modulo properly induced forms

`TwistedEllipticQuotientStatement` relates cuspidality on p. 977
to the spectral conclusions (6) and (7) on p. 978 of
Mœglin–Waldspurger, vol. 2, VIII.4.4. It uses the nonarchimedean
measured pair, local induction and compatible expansions of
[TwistedMeasuredDefect](TwistedMeasuredDefect.md). Use the specified
character, discriminant normalization, orbital measures and Haar
coordinates. The test \(f\) ranges over the domain with the exceptional
class restriction of VIII.4.4, p. 975.

Let \(Z\) be the span of the transposes of normalized compact constant
terms applied to **all** linear forms on the lower compact orbital
quotients. The sum runs over Levi chains for which the composite
`U.L.levi ≫ U.L.incl` from the lower group scheme into \(M\) is
not an isomorphism. This is the properness criterion of
`Weighted.Intermediate`. The chain must also carry
[the descent inputs](TwistedCuspidal.md) for the given comparison
domain, including strict inclusion of the supplied height subspaces.
There is a unique linear map on the quotient of the compact orbital
dual by \(Z\) with values in linear maps from tests to height functions
such that
\[
 Q([\chi])(f)(a)=
   \chi\bigl(\operatorname{component}_a(\epsilon_{\tilde M}(f))\bigr).
\]
This part requires no choice of spectral parameters.

The second assertion uses a single linear lift of the local map to
almost compact tests, each bi-invariant under a compact open subgroup.
Fix a character tower representing the ordinary maps, a full lattice,
compatible height coordinates for the bottom Levi and a map \(k\)
on compact classes respecting the bottom identification on every
component. Assume smoothness and coroot rationality of the input
weighted characters as in [TwistedThetaSpectrum](TwistedThetaSpectrum.md).
For fixed \(f\) consider two spaces of linear forms.

* \(U\) is the span of the bottom traces pulled back by \(k\).
* \(E_f\) is the span of forms admitting an
  [elliptic expansion](TwistedTransferSpectrum.md) for the endoscopic
  class of \(f\). This includes the period twist, uniqueness, lattice
  support and auxiliary spectral hypotheses.

For each subspace \(\pi\le (U\cap E_f)+Z\), the height coefficients
decrease rapidly on every form in \(\pi\), and the spectral functions
extend to coroot-rational functions as in VIII.1.8(2), p. 952.
The lift has these properties on the pullbacks of the forms, with
regular orbital values given by \(I^{\mathcal E}-I\). The reduction
uses linear combinations separately on the ordinary and endoscopic
sides, and the two presentations may have different labels.
To apply this conclusion to a specified tempered family one needs
the stated containment of its span. The statement makes no assertion
of spectral spanning for a general group.
