# Recovering the weighted Fourier transform from translated Tate integrals

`Langlands.Endoscopy.TateRecovery.recovery` proves
[`RecoveryStatement`](TateRecoveryStatement.md) over a nonarchimedean local
field $F$ of any characteristic. Let $\psi$ be a nontrivial continuous unitary
additive character, $\mu$ a self-dual additive Haar measure for $\psi$, and
$\chi$ a continuous unitary character of $F^\times$. Suppose that the
Schwartz–Bruhat function $\varphi$ has Fourier transform with compact support
disjoint from zero. Put $\varphi_b(y)=\varphi(y+b)$. For every $s\in\mathbb C$
and $a\in F^\times$,

$$
\int_F Z(1-s,\chi^{-1},\widehat{\varphi_b})\psi(ab)\,d\mu(b)
=\widehat\varphi(a)\chi(a)^{-1}|a|_F^{-s}.
$$

Each inner Tate integral converges absolutely, as does the outer integral.
These are assertions about iterated integration. The proof never interchanges
the two integrals.

This is the nonarchimedean case of Lemma 2.7.1 in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 55–56
(registered PDF `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The [definitions](TateRecovery.md) use the positive Fourier kernel and
$d^\times x=|x|_F^{-1}d\mu(x)$.

## Proof

Let $\Phi$ be the extension by zero of
$\widehat\varphi(x)\chi(x)^{-1}|x|_F^{-s}$ from $F^\times$ to $F$.
By [`zetaFourier`](TateRecoveryZetaFourier.md), $\Phi$ is a Schwartz–Bruhat
function and for each $b$ the absolutely convergent inner integral equals
$\widehat\Phi(-b)$. The sign comes from translation by $+b$ and the exponent
from combining $|x|_F^{1-s}$ with the density $|x|_F^{-1}$. Support away from
zero allows this step for arbitrary $s$.

For the outer integral, define $K(t)=\psi(t(-a))\widehat\Phi(t)$.
Its reflection is exactly the required integrand since

$$
K(-b)=\psi((-b)(-a))\widehat\Phi(-b)
=Z(1-s,\chi^{-1},\widehat{\varphi_b})\psi(ab).
$$

The first part of [`IsSelfDual`](../HarmonicAnalysis/Basic.md) applied to
$\Phi$ at $-a$ gives integrability of $K$. Regular additive Haar measure is
invariant under negation, so `Integrable.comp_neg` gives integrability of
$b\mapsto K(-b)$. The same invariance (`integral_neg_eq_self`) and the second
part of `IsSelfDual` give

$$
\int_F K(-b)\,d\mu(b)=\int_F K(t)\,d\mu(t)
=\widehat{\widehat\Phi}(-a)=\Phi(-(-a))=\Phi(a).
$$

Finally `auxiliary_coe` evaluates $\Phi$ at the unit $a$. The inclusion of
$\mathbb C^\times$ into $\mathbb C$ carries the inverse of $\chi(a)$ to its
complex reciprocal, giving the stated formula.
