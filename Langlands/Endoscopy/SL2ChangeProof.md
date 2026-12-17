# Inversion in the SL₂ intertwining integral

`Langlands.Endoscopy.SL2.changeOfVariables` proves
[`ChangeOfVariablesStatement`](SL2Change.md). Let $F$ be a finite extension
of $\mathbb Q_p$ with its supplied local field data, $dx$ any additive Haar
measure, $\chi$ a unitary character of $F^\times$ and $\Re s>0$. For every
Schwartz–Bruhat function $\varphi$ and $b\in F$, both sides of

$$
\int_F f_\varphi(u(x)u(b))\,dx = \chi(-1) Z(s,\chi,\varphi_b),
\qquad \varphi_b(a)=\varphi(a+b),
$$

converge absolutely. Here $u$ is `chart` and $f_\varphi$ is `test χ s φ`
from [the open-cell model](SL2Model.md).

## Convergence of the translate

Translation by $b$ is a homeomorphism, so $\varphi_b$ is locally constant
with compact support. For the chosen uniformizer $\pi$ and residue cardinality
$q>1$, unitarity gives

$$
|\chi(\pi)|\exp(-\Re(s)\log q)=q^{-\Re(s)}<1.
$$

This is `ConvergesAt`. Hence
[`PadicAbelian.zeta_integrable`](../LocalFactor/Abelian/ZetaConvergence.md)
applies to $\varphi_b$. By [`TateRecovery.padicZeta`](TateRecoveryPadicZeta.md),
$H(a)=\varphi_b(a)\chi(a)|a|^s$ is integrable for $d^\times a=|a|^{-1}da$
on $F^\times$, and its integral is the additive form `PadicAbelian.zeta`
used in the statement.

## From the chart to multiplicative measure

Multiplying the matrices in `chart_matrix` gives the bottom row $(x,xb-1)$.
At $x=0$ the test vanishes by definition. For $x\ne0$, the chart coordinate
is $x^{-1}(xb-1)=-x^{-1}+b$. Taking the logarithm of $|x^{-1}|=|x|^{-1}$
gives the sign change in the complex exponent. Thus `test_chart_product`
identifies the test with

$$
\varphi_b(-x^{-1})\chi^{-1}(x)|x|^{-s-1}.
$$

Apply `TateRecovery.tateIntegral_to_additive` with the function
$y\mapsto\varphi_b(-y^{-1})$, character $\chi^{-1}$ and exponent $-s$.
This comparison transfers both integrability and the integral between
the original chart test against $dx$ and the following function against
$d^\times x$ on $F^\times$.

$$
\varphi_b(-x^{-1})\chi^{-1}(x)|x|^{-s}=\chi(-1)H(-1/x).
$$

The equality is `tateIntegrand_inversion`, since $(-1)(-1/x)=x^{-1}$
and $|-1/x|=|x|^{-1}$. By
[`TateRecovery.multiplicativeHaar`](TateRecoveryHaar.md), $d^\times x$ is
Haar on the locally compact second countable abelian group $F^\times$.
Inversion and left translation by $-1$ preserve it. Mathlib's
`Integrable.comp_div_left` and `integral_div_left_eq_self` therefore
transfer the convergence of $H$ and give the asserted value of the integral.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
pp. 55–56 for $Z$ and $d^\times x$, pp. 58–59 for the substitution in the
proof of Proposition 2.7.3. The registered PDF `agikms-2410-13504-v3-pdf`
has SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The substitution uses the same additive measure on both sides and requires
neither self-duality nor a support condition on $\widehat\varphi$. The proof
ends before the paper applies the functional equation.
