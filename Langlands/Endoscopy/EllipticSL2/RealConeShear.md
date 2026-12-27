# Invariant measures in the logarithmic plane

For the orbit of a real Jordan block of sign \(\varepsilon=\pm1\), consider
coordinates \((r,t)=(a-x,\log|b|)\) for matrices with upper row \((a,b)\),
trace \(2x\) and \(\varepsilon b>0\). Conjugation \(n^{-1}\delta n\) by
a lower unipotent with lower entry \(\varepsilon s\) changes \(r\) by
\(s e^t\) and fixes \(t\). This motivates `shear`. The measure lemma here
is internal to the plane calculation and assumes the indicated invariances.

Let \(\nu\) be an s-finite measure on the plane invariant under all these
shears \(S_s\). Then `horizontal_preserving` proves invariance under every
constant horizontal translation. For a nonnegative measurable \(f\), put
\(R(r,t)=r/e^t\) and \(\psi=1_{[0,1]}\). Tonelli's theorem, invariance and
\(R(S_s p)=R(p)+s\) give
\[
\int f\,d\nu = \iint f(p)\psi(s-R(p))\,ds\,d\nu(p)
=\int \psi(-R(p))\int f(S_s p)\,ds\,d\nu(p).
\]
Translating \(f\) horizontally by \(a\) translates the inner integral's
variable by \(a/e^t\). Apply this identity to indicators of measurable
sets. This is a nonnegative integral version of the averaging argument
in `RealPlane.integral_translate`.

`haar_of_shear` adds invariance under vertical translations and concludes
that a nonzero such measure finite on compact sets is additive Haar.
