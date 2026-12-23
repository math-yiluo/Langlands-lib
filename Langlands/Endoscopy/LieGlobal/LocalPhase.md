# Local Fourier pairing and a nonvanishing test

`LocalPhaseStatement` gives the local phase identity for spaces admitting
a compact open exhaustion. Its application is the nonarchimedean part
of the product of Weil constants in Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §1.1, p. 154 and §10.11, p. 229. The
formulation for general characters of second degree derives from
[`Theta.integral_convolution`](../../Theta/WeilIndex/Defs.md).

Let \(q\) be a locally constant unitary character of second degree,
\(b(x,y)=q(x+y)q(x)^{-1}q(y)^{-1}\) its self-dual bicharacter and
\(\mu\) any additive Haar measure. Write \(C_\mu(b)\) for the real
Fourier inversion constant of this measure and pairing. For every
Schwartz–Bruhat test \(f\) the two integrals converge absolutely and
\[
 \int \widehat f_{\mu,b}(x)q(x)\,d\mu(x)
  = \sqrt{C_\mu(b)}\,\gamma(q)\int f(x)q(x)^{-1}\,d\mu(x).
\]
The transform has kernel \(b(x,y)\) with positive sign. The square root
is one for the self-dual measure. The phase \(\gamma(q)\) is the same
`Theta.weilIndex` used in `LieKernel.Kernel.gamma` for the character
of the half quadratic form.

The statement also provides a compact open additive subgroup on which
\(q=1\). Its indicator is a Schwartz–Bruhat function with nonzero
inverse-phase integral. This supplies a test for comparing constants
when factoring [the adelic identity](AdelicPhase.md).
