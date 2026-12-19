# The Tate factor on the open-chart tests for SL₂

`Langlands.Endoscopy.SL2.testSection` proves
[`TestSectionStatement`](SL2Test.md) over any finite extension $F$ of
$\mathbb Q_p$ with the given local field data. Take a unitary character $\chi$
of $F^\times$, a nontrivial unitary additive character $\psi$ and a self-dual
additive Haar measure $\mu$ for $\psi$. On $0<\Re(s)<1$, write
$\gamma=\gamma(s,\chi,\psi)$ for `tateGamma` with this measure. Then

$$
\gamma\,\Omega(Jf_\phi)=\Omega(f_\phi)=\widehat\phi(-1)
$$

for every Schwartz–Bruhat $\phi$ whose Fourier transform has compact support
disjoint from zero. Here $J$ is the unnormalized intertwining integral and
$\Omega$ uses the phase $\psi(-b)$. This identity determines $\gamma$ uniquely
among scalars working on these tests.

This is the test calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.7, Proposition 2.7.3 and its proof on
pp. 58–59, using (FE) and Lemma 2.7.1 on pp. 55–56. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The calculation uses convergent iterated integrals throughout. It requires
neither absolute convergence on the product space nor meromorphic continuation.

## The inner integral

Put $u(b)=\widetilde w^{-1}n(b)$ and $\phi_b(x)=\phi(x+b)$.
[`changeOfVariables`](SL2ChangeProof.md) gives absolute convergence at each
$u(b)$ and the equality

$$
(Jf_\phi)(u(b))=\chi(-1) Z(s,\chi,\phi_b).
$$

By [`translation`](TateRecoveryTranslation.md), $\phi_b$ is again a
Schwartz–Bruhat function. Apply [`tateStrip`](TateStripProof.md) to this
function. For the transformed test, [`padicZeta`](TateRecoveryPadicZeta.md)
identifies the integral using $d^\times x=d\mu(x)/|x|$ with the additive
form in the functional equation. Thus `translatedZeta` is

$$
Z_b=Z(1-s,\chi^{-1},\widehat{\phi_b})=\gamma Z(s,\chi,\phi_b).
$$

Since `tateStrip` gives $\gamma\ne 0$, the inner integral equals
$\chi(-1)Z_b/\gamma$.

## The two Jacquet integrals

By [`testModel`](SL2TestModel.md), $f_\phi$ belongs to the normalized smooth
induction and $f_\phi(u(b))=\phi(b)$. The source integrand is therefore
$\psi(b\cdot(-1))\phi(b)$. It is integrable by
[`fourierIntegrand_integrable`](../HarmonicAnalysis/Basic.md), and its
integral is the positive Fourier transform at $-1$.

For the target, apply [`recovery`](TateRecoveryProof.md) with $a=-1$.
Here the support condition on $\widehat\phi$ enters. The function
$g(b)=Z_b\psi(-b)$ is integrable and, since $|-1|^{-s}=1$,

$$
\int_F g(b)\,d\mu(b)=\widehat\phi(-1)\chi(-1)^{-1}.
$$

The target integrand is the constant multiple $(\chi(-1)/\gamma)g(b)$,
so it too is integrable. Pulling the constant outside and multiplying by
$\gamma$ cancels both factors, since $\chi(-1)$ is a unit.

## A test determining the scalar

For the section $v$ built from [`unitTest`](TateRecoveryExample.md), the
Fourier transform is the indicator of $\mathcal O_F^\times$. Its support
avoids zero and its value at $-1$ is one. Thus
$\gamma\,\Omega(Jv)=\Omega(v)=1$, which implies $\Omega(Jv)\ne 0$.
Any scalar $c$ satisfying the same comparison on every allowed test has
$c\,\Omega(Jv)=\gamma\,\Omega(Jv)$, so cancellation gives $c=\gamma$.
The comparison already proved gives the converse.
