# Proof of the archimedean sign test

The theorem `archPhase` proves [the sign assertion](ArchPhase.md).
For every diagonal coefficient \(d_i\) and complex place \(w\), take a
square root \(s_{iw}\) of \(w(bd_i)\). Invertibility makes all these roots
nonzero. The real and imaginary parts of \(s_{iw}x_{iw}\) give a real
linear homeomorphism \(e\) onto \(E\times E\), where \(E\) has one real
coordinate per pair \((i,w)\). There are no real places. By the
[mixed trace formula](../../Automorphic/CuspidalWhittaker/MixedTraceFormula.md),
the trace of the diagonal pairing becomes the difference of two copies
of twice the real dot product. Hence the character at \(t=1\) splits as
\(D\otimes\overline D\), and the half phase splits as
\(q\otimes\overline q\), where \(q\) is smooth and nowhere zero.

Fix additive Haar measure \(\nu\) on \(E\). The image of volume under
\(e\) is \(c(\nu\otimes\nu)\) with \(c>0\) by Haar uniqueness. Take a
nonnegative smooth compactly supported real function \(u\) equal to one
at zero. Its integral is strictly positive. Set \(f=uq\) and pull
\(f\otimes\overline f\) back by \(e\) to obtain a smooth compactly
supported Schwartz function. The inverse-phase integral cancels both
phases and equals \(c(\int u\,d\nu)^2\).

Writing \(F(z)=\int D(z,y) f(y)\,d\nu(y)\), the Fourier transform in
these coordinates is \(c F\otimes\overline F\). A second application of
product integration gives the Fourier-phase integral as
\(c^2 |\int F q\,d\nu|^2\). This proves the weak sign without a
nonvanishing assumption on that last integral.
