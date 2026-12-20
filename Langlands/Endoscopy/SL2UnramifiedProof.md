# The unramified SL₂ coefficient and its quadratic sign

`Langlands.Endoscopy.SL2.unramified` proves
[`SL2.UnramifiedStatement`](SL2Unramified.md) by applying the open-chart
calculation [`SL2.testSection`](SL2TestProof.md) to two self-dual Fourier pairs.
Let $F$ be the supplied p-adic field, $\pi$ its chosen uniformizer and $q$
its residue cardinality. We work with unramified unitary $\chi$ and
$0<\operatorname{Re}s<1$.

## Evaluating the section for a self-dual pair

For a self-dual pair $(\xi,\nu)$, take the Schwartz–Bruhat function
$\phi$ given by `TateRecovery.unitTest` for this pair. Its positive Fourier
transform is the indicator of $\mathcal O_F^\times$, supported away from
zero. The clause of `testSection` for all such tests thus puts
$v=\texttt{test}\ \chi\ s\ \phi$ in normalized smooth induction. The
unit-test identities give

$$
\gamma\ne 0,\qquad \omega_{\xi,\nu}(v)=1,\qquad
\gamma\,\omega_{\xi,\nu}(J_\nu v)=1.
$$

The value $1$ on the source reflects evaluation at $-1$ for the phase
$\xi(-b)$. Cancelling $\gamma$ gives the target value $\gamma^{-1}$.
The local argument `evaluate` packages these conclusions as `UnitTestValue`
for any explicit value of $\gamma$. Each application constructs the
section from the Fourier transform for its own pair.

## Conductors, masses and Euler factors

Suppose $n(\psi)=0$ and $\mu$ is self-dual for $\psi$. Applied to this
measure, `HeckeFunctionalEquation.selfDualHaar_integerRing_eq_one` gives
$\mu(\mathcal O_F)=1$, and `epsilon_eq_one_of_conductors_eq_zero` gives
$\varepsilon(s,\chi,\psi,\mu)=1$. By `multiplicativeConductor_inv_eq`,
$\chi^{-1}$ also has conductor exponent zero. Expanding `ordinaryGamma`
and the two Euler factors, and writing $\alpha=\chi(\pi)$, gives

$$
\gamma(s,\chi,\psi,\mu)
=\frac{L(1-s,\chi^{-1})}{L(s,\chi)}
=\frac{1-\alpha q^{-s}}{1-\alpha^{-1}q^{s-1}}=:E.
$$

For $\psi'(x)=\psi(\pi x)$ the additive conductor increases by
$\operatorname{ord}(\pi)=1$. By `scaledHaar_isSelfDual`, the corresponding
self-dual measure is $\mu'=|\pi|_F^{1/2}\mu$. Since $|\pi|_F=q^{-1}$,
`scaledHaar_measure` gives $\mu'(\mathcal O_F)=\sqrt{q^{-1}}$.
Now `tateGamma_scale` and `absPower_uniformizer` give

$$
\gamma(s,\chi,\psi',\mu')=\alpha q^{1/2-s}E.
$$

Applying `evaluate` to these two identities proves both test values.

## The sign at the center

The character $\eta(x)=(-1)^{\operatorname{ord}(x)}$ is trivial on
integral units, so `multiplicativeConductor_eq_zero_iff` applies. Its
unitarity follows from `norm_unramifiedCharacter`, and $\eta(\pi)=-1$.
At $s=1/2$ the numerator and denominator of $E$ coincide. The first
`UnitTestValue` gives $E\ne0$, which rules out a zero denominator even
with Lean's total division. Hence $E=1$. The remaining spectral factor
is $q^0=1$, so the second coefficient is $-1$.

This calculation uses the conventions of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §2.7, pp. 55–56 (Fourier
kernel and (FE)) and pp. 58–59 (the pinned chart and Proposition 2.7.3).
The two explicit values follow by the [scaling laws](TateScale.md) and
the unramified Euler formula. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
