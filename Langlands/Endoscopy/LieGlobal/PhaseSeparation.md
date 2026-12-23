# Separating the infinite and finite factors

`PhaseSeparationStatement` is the first factorization of the
[adelic half-phase identity](AdelicPhase.md) for the product of Weil
constants in Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §1.1, p. 154 and §10.11, p. 229. It is a derived integral equation
for a number field \(k\) with compact adelic quotient and a nonsingular
symmetric rational matrix \(B\). It allows real as well as complex places.

Let \(\psi\) be a standard additive character of the adeles. Write
\(\psi(x)=\psi_0(bx)\) for the [trace character](../../Global/RankinSelberg/EqualAnalyticCharacter.md)
\(\psi_0\) and a rational parameter \(b\). The equation applies to any
such parameter. On rows over a ring receiving \(k\), `gramValue` evaluates
\(x B y^t\). For \(t\in k\), `archGramCharacter` gives
\(A_t(x,y)=\exp(2\pi i\operatorname{Tr}_\infty(bt x B y^t))\) and
`finiteGramCharacter` gives \(D_t(x,y)=\psi(0,t x B y^t)\).

Write \(\mu_\infty\) for volume on the mixed archimedean rows and
\(\mu_f\) for additive Haar measure `Measure.addHaar` on the finite rows.
For either character family \(E\) with its measure \(\mu\), put
\(q(x)=E_{1/2}(x,x)\). The two integrals `phaseResponse` and
`inversePhaseIntegral` are
\[
 R_E(f)=\int\left(\int E_1(x,y) f(y)\,d\mu(y)\right)q(x)\,d\mu(x),
 \qquad I_E(f)=\int f(x)q(x)^{-1}\,d\mu(x).
\]
For every archimedean Schwartz function \(g\) and every locally constant
compactly supported function \(h\) on the finite rows, the claim is
\[
 c\,R_A(g) R_D(h)=I_A(g) I_D(h).
\]
Here \(c\) is [`rowConstant`](../../Global/RankinSelberg/EqualAnalyticProduct.md),
the positive ratio of covolume-one Haar measure to
\(\mu_\infty\otimes\mu_f\). The Fourier side uses one more integration.
The equation keeps the finite adeles together. It makes no evaluation of
the individual local factors.
