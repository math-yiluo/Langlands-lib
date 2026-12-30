# The measured Schwartz lift in the original twisted height space

`twistedHaarSchwartz` proves
[TwistedHaarSchwartzStatement](TwistedHaarSchwartz.md) under its two
local induction hypotheses, expansion hypothesis and descent coverage.
The [Haar line construction](TwistedHaarEpsilonProof.md) gives the
measured map \(E\). The [elliptic quotient argument](TwistedEllipticQuotientProof.md)
gives a linear representative \(u_0\) of the unmeasured epsilon class.
Compose \(u_0\) with the fixed input coordinate and the inverse of the
fixed Levi test coordinate to get the measured lift \(u\). Both maps
are chosen before the lattice and spectral data.

For \(dm=b\,dm_0\) put \(x=b^{-1}[f]_{dg_0}\). Linearity of \(u_0\) and
the coordinate formula for \(E\) give
\[
  g=[u(f)]_{dm}=u_0(x),\qquad [E(f)]_{dm}=\epsilon(x)
\]
with the second equality in the almost compact quotient. Thus \(g\)
represents the indicated class and is bi-invariant under some compact
open subgroup.

## Returning to the height group

Let \(e:\Gamma\to\Lambda\) identify the original height group with a full
lattice in \(V\). Choose a real basis of \(V\) whose integer span is
\(\Lambda\). In `inverse_projection`, prescribe the values of \(e^{-1}\)
on this basis to define a real linear map \(p\) to the space of functions
on the fixed rational characters. Induction on the integer span shows
that \(p|_\Lambda=e^{-1}\), in particular \(p(e(y))=y\).

Suppose that the coefficients \(c\) on \(\Gamma\) and \(d\) on \(\Lambda\)
satisfy \(d(e(y))=c(y)\). For each real linear form \(l\) on the original
space, the estimate for \(l\circ p\) at \(e(y)\) gives the required bound
on \(|l(y)|^N\|c(y)\|\). `return_series` reindexes the Fourier sum by
\(e\). The phases at \(l\) and \(l\circ p\) agree term by term, so a
rational extension on the lattice torus pulls back to an extension of
the original series.

In `return_rational`, [pullback preserves the regular numerator](InducedSpectrumProof.md).
It changes each pair \((v,a)\) in the denominator list to \((p(v),a)\),
so the new denominator is exactly the pullback of the old one. For an
exponent \(v=s r_i\ne 0\) with \(s>0\), linearity gives
\(p(v)=s p(r_i)\), and injectivity on the lattice gives \(p(v)\ne 0\).
This uses only the lattice exponents that occur in the denominator.
The rationality identity is required wherever this denominator is nonzero.

## Scope of the spectrum

Use a character tower representing the ordinary maps, its rationality
at the bottom and the stipulated compatibility of the bottom map with
compact components. Apply `twistedEllipticQuotient` for the input \(x\)
with the height change supplied by `Epsilon.heightChange`. The trace
space must lie in
\[
 (\mathrm{ordinary}\cap\mathrm{elliptic})+\texttt{inducedForms C I},
\]
where the elliptic expansions refer to the endoscopic class of \(x\).
The height change identifies compact components at \(y\) and \(e(y)\),
giving exactly the coefficient identity above for each allowed form.
Transporting the estimates and rationality yields `HasSpectrum` for
\([E(f)]_{dm}\) with rays \(p\circ r\).

Finally `orbitalClassCoefficient` identifies these coefficients with
those of \(g\) against the corresponding test distributions. The regular
orbital formula in [the measured comparison](TwistedMeasuredDefectProof.md)
gives \(I^{\mathcal E}-I\) at \(x\) on the common regular locus.
