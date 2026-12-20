# Proof of the mixed gamma comparison in the main diagram

`Langlands.Endoscopy.CoTempered.MainDiagram.diagramGamma` proves
[`DiagramGammaStatement`](DiagramGamma.md). The notation is that of the
statement page. $X=\phi_A$ and $Y=\phi_B$ are the Langlands
representations associated with the Arthur representations $A$ and $B$, and
$Z$ is the second residual parameter. The automorphism $c$ of $W_E$ given by
`weilAction` is the identity or the action of the chosen quadratic lift, and
$g$ intertwines the infinitesimal parameters $\lambda_Y$ and $\lambda_Z$.
For $T=Y,Z$ put $D_T=X\otimes T^\vee$, so that `mixedFactor` is the
normalized modified gamma factor $M_T$ of $D_T$. Write ${}^cX$ for the
Langlands representation associated with the conjugated GL block
`conjugateBlock`, so that $U={}^cX\otimes Y$ and $V={}^cX\otimes Z$.

The proof combines two results of the Library on modified gamma factors:
`normalizedGamma_div_conjugate`, the case of Proposition A.1.2 for
[common infinitesimal parameters](../Parameter/GammaCancellation.md), and
`normalizedGamma_order`, the exponent of Lemma 1.7.3 in
[the gamma product module](../Parameter/GammaProduct.md).

## Forms on the associated parameters

A form for $\rho$ is an invertible matrix $J$ with
$J\rho(t)=({}^t\rho(c\,t)^{-1})J$ for all $t$, as in `IsConjugateSelfDual`.
The automorphism $c$ preserves the norm character (`norm_fixed`) and the
diagonal element of $\mathrm{SL}_2$ defined by the norm (`diagonal_fixed`).
For a quadratic lift these are its fields `norm_action` and
`diagonal_action`. The associated Langlands representation evaluates the
second $\mathrm{SL}_2$ factor at this diagonal element. Hence a form for an
Arthur representation is also a form for its associated Langlands
representation (`associated_dual`). This gives a form for $Y$, and $Z$ has
one by hypothesis. The defining identity of a form $J$ for $A$, evaluated at
$c(t)$, says that $J$ is also a form for the conjugated block ${}^cA$, which
is $A$ precomposed with $c$. So ${}^cX$ has a form too.

`tensor_pairing` takes forms $J$ and $K$ for $P$ and $Q$ to the form
$J\otimes K$ for $P\otimes Q$. This uses the multiplicativity of the
Kronecker product and its compatibility with transposition
(`tensorMatrix_mul`, `tensorMatrix_transpose`). `conjugateDualityPairing`
and `invariantPairing_iff` turn this form into a `ConjugatePairing` for $c$.

## The quotient

`translatedDual` is $T^\vee$ precomposed with $c$, which is $T^\vee$ itself
in the identity case. Since $c$ fixes the norm diagonal, `translate_tensor`
shows that $D_T$ precomposed with $c$ on $W_E$ is
${}^cX\otimes{}^c(T^\vee)$. A form $J_T$ for $T$ intertwines $T$ with
${}^c(T^\vee)$. So $1\otimes J_T$ intertwines ${}^cX\otimes T$ with
${}^cX\otimes{}^c(T^\vee)$, and `normalizedGamma_congr` makes their
normalized gamma factors equal (`translate_gamma`). Thus the factors of $U$
and $V$ are those of the $c$-translates of $D_Y$ and $D_Z$.

Since $g\lambda_Y(w)=\lambda_Z(w)g$, the inverse transpose of $g$
intertwines the infinitesimal parameters of $Y^\vee$ and $Z^\vee$.
Tensored with the identity on $X$, it intertwines the infinitesimal
parameters of $D_Y$ and $D_Z$ (`tensorGL_intertwine`).
`normalizedGamma_div_conjugate`, applied to the norm-preserving
automorphism $c$, identifies the quotient of the factors of the translates
with $M_Y(z)/M_Z(z)$ at every $z$, with Lean's total division. It cancels
the epsilon factors of the quotient through the common infinitesimal
parameter. The argument does not use invariance of a single epsilon factor
under conjugation.

## Nonvanishing and the sign

Two applications of `normalizedGamma_eventually_ne_zero` at $0$ show that
$M_Y$ and $M_Z$ do not vanish on a punctured neighbourhood of zero.

For the extension, `tensor_pairing` gives pairings for $c$ on $U$ and $V$
from the forms for ${}^cX$, $Y$ and $Z$. The matrix $1\otimes g$
intertwines $\lambda_U$ with $\lambda_V$. `normalizedGamma_order`, given
the proved statements `wdCorrectionSubquotient` and `gammaSign`, then shows
that $\gamma(z,U)/\gamma(z,V)$ extends at zero with value
$(-1)^{m_U-m_V}$. Here $m_T$ is `artinOrder`, and the difference is taken
numerator minus denominator.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7, Lemma 1.7.3 p. 26, Theorem 6.5.1 p. 114 and Steps 3–4 pp. 115–117,
Proposition A.1.2 p. 139.
