# An archimedean test over a totally complex field

`ArchPhaseStatement` concerns the [separated quadratic Fourier integrals](PhaseSeparation.md).
Let \(k\) be a totally complex number field, let \(B\) be an invertible
diagonal matrix of size \(n\) over \(k\), and fix \(b\in k^\times\).
On the archimedean rows with volume measure use the character family
\[
 A_t(x,y)=\exp(2\pi i \operatorname{Tr}_\infty(bt x B y^t)).
\]
There is a Schwartz function \(g\) for which the two complex integrals
\[
 \int g(x)A_{1/2}(x,x)^{-1}\,dx,\qquad
 \int\left(\int A_1(x,y) g(y)\,dy\right)A_{1/2}(x,x)\,dx
\]
are real, the first strictly positive and the second nonnegative.

This is an auxiliary assertion for the product of Weil constants used by
Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1,
p. 154 and §10.11, p. 229. At each complex place the real trace pairing
splits into opposite real forms of equal dimension. Pairing a test on
one half with its conjugate on the other half permits a sign argument
without specifying the magnitude of an archimedean Fourier constant.
The assertion leaves open whether the second integral vanishes.
