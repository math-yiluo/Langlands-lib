# The unramified SL₂ coefficient under uniformizer scaling

Let $F$ be a p-adic field with topological data $T$, uniformizer $\pi$
and residue cardinality $q$. Take an additive character $\psi$ of
conductor exponent zero and its self-dual Haar measure $\mu$. The lemma
`SL2.exists_conductorZero_pair` constructs such data by scaling a character
of exponent $n$ by $\pi^{-n}$ and taking a self-dual measure for the result.

For the positive Fourier kernel $\psi(xy)$ let $\phi$ be `TateRecovery.unitTest`,
whose transform is the indicator of $\mathcal O_F^\times$. Write $v$ for
`SL2.test χ s φ`, the extension from the chart $w^{-1}u(b)$ by zero on the
closed cell. The predicate `SL2.UnitTestValue` at $z$ requires self-duality
and membership of $v$ in normalized induction, together with

$$
\gamma(s,\chi,\psi,\mu)=z\ne0,\qquad
\omega_{\psi,\mu}(v)=1,\qquad
\omega_{\psi,\mu}(J_\mu v)=z^{-1}.
$$

Here $\gamma$ is `TateRecovery.tateGamma`, $\omega$ integrates against
$\psi(-b)$, and $J_\mu$ is the unnormalized `SL2.intertwine`. The Fourier
transform takes value $1$ at $-1$. Thus this test detects the coefficient
in $\omega(v)=\gamma\,\omega(Jv)$.

`Langlands.Endoscopy.SL2.UnramifiedStatement` asks for these identities
for every unramified unitary $\chi$ and $0<\operatorname{Re}s<1$. Put
$\alpha=\chi(\pi)$ and

$$
E=\frac{1-\alpha q^{-s}}{1-\alpha^{-1}q^{s-1}}.
$$

The two instances, each using the test formed with its own Fourier data, are

| character | measure | conductor exponent | mass of $\mathcal O_F$ | $z$ |
|---|---|---|---|---|
| $\psi$ | $\mu$ | $0$ (hypothesis) | $1$ | $E$ |
| $\psi(\pi\,\cdot)$ | $q^{-1/2}\mu$ | $1$ | $\sqrt{q^{-1}}$ | $\alpha q^{1/2-s}E$ |

The first expression for $z$ is the unramified ratio
$L(1-s,\chi^{-1})/L(s,\chi)$ with epsilon factor $1$. For the second,
`TateRecovery.tateGamma_scale` proves for arbitrary $a\in F^\times$ that
changing the pair to $\psi(a\,\cdot), |a|_F^{1/2}\mu$ multiplies the gamma
expression by $\chi(a)|a|_F^{s-1/2}$. The proof uses `epsilon_scale` and
leaves the two $L$-factors unchanged. This algebraic identity of the chosen
representatives assigns no analytic value at a pole.

The statement also singles out $\eta(x)=(-1)^{\operatorname{ord}(x)}$ at
$s=1/2$. The Euler factors cancel, and $\eta(\pi)=-1$ changes $z$ from
$1$ to $-1$. This verifies a nontrivial change of conductor if the statement
holds. An unramified character is trivial on $-1$, so this example alone
cannot distinguish the two Fourier signs.

This is a derived specialization of the conventions in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 55–56
(Fourier transform and (FE)) and 58–59 (Proposition 2.7.3).
The registered PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
