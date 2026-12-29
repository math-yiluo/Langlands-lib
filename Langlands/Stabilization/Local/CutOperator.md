# A compact height cutoff on a twisted character

`CutOperator.Statement` is an auxiliary step in the passage from the
frequency-dependent representations of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
p. 1206, to the spectral integrals of X.7.2–X.7.3, pp. 1230–1233.
It makes explicit the effect of a compact cut on a single representation
in the normalization of `AdelicDiscreteModel`.

For an adelic omega representation \(\pi\) and an almost compact test
\(h\) with specified compact cuts, `Uncut` describes operators \(T(u)\)
on the test-generated core of \(\pi\). Their images lie in a common
finite-dimensional subspace. For every core vector \(x\) and continuous
linear functional \(\ell\) on the representation space, assume
\[
 a(y)=h(y)\ell(\pi(y)\,\mathrm{twist}(x))
\]
is integrable for the left Haar measure and that
\[
 \ell(T(u)x)=\int e^{-2\pi i\langle H(y),u\rangle}a(y)\,dy .
\]
Here \(H\) is the model height. Existence of such a family is an input.

Let \(f\) be the compact test given by multiplying the cut \(b_X(H)h\)
by the same negative phase at frequency \(p\), with \(b_X\) smooth.
The matrix coefficient of the twisted test operator of \(f\) is the
integral of \(\ell(T(u)x)\widehat b_X(p-u)\). The corresponding trace
integrand is integrable and
\[
  \operatorname{character}_\pi(f)=
     \int \operatorname{tr}(T(u))\,\widehat b_X(p-u)\,du .
\]
The trace is the finite-rank trace on the core. This formula provides
the individual compact terms used in the selected spectral expansion.
