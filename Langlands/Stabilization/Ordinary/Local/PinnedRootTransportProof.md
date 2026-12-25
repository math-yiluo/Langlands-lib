# Proof of the two sign comparisons

`Langlands.Stabilization.Ordinary.Local.pinnedRootTransport` proves
[`PinnedRootTransportStatement`](PinnedRootTransport.md), the transport
calculation from Arthur, *A stable trace formula III*, §6, pp. 82–84.

`compareProducts` compares lifts of two factorizations $gx=yj$.
Write their multiplication errors as $a,b\in T[2]$. Then
$$
n(g)n(x)=(ab^{-1})n(y)n(j).
$$
Commutativity in $T$ gives $(ab^{-1})^2=1$. This argument does not
require a chosen lift of the identity to be the identity.

For each root $\alpha$, choose $b(\alpha)\in D$ and $x(\alpha)$ carrying
$b(\alpha)$ to $\alpha$. Define
$F_\alpha=\operatorname{Int}(n(x(\alpha))) f_{b(\alpha)}$.
Simple-to-simple compatibility gives $F_\alpha=f_\alpha$ on $D$.
For $g\in\Omega$, set $x=x(\alpha)$, $y=x(g\alpha)$ and $j=y^{-1}gx$.
Then $j b(\alpha)=b(g\alpha)$, so the same compatibility applies to
$n(j)$. The comparison of $gx$ with $yj$ now gives
$$
\operatorname{Int}(n(g)) F_\alpha=\operatorname{Int}(u) F_{g\alpha}
$$
with one $u\in T[2]$ valid for the entire homomorphism.

For the reflection comparison use `compareProducts` again, this time
with $x r(b(\alpha))=r(\alpha)x$. Substituting
$f_{b(\alpha)}(s)=n(r(b(\alpha)))$ and cancelling $n(x)$ yields
$F_\alpha(s)n(r(\alpha))^{-1}\in T[2]$.

For the character comparison, `signOfTransport` considers an exact
transporter $m$ with $t=mn(g)^{-1}\in T$. Conjugation by $tu$ fixes
the image of $F_{g\alpha}$ pointwise, so that $\chi(tu)=1$. Squaring
and using $u^2=1$ gives $\chi(t)^2=1$.

## Hypotheses

Every hypothesis of the statement is used. The condition that each
$\Omega$-orbit meets $D$ supplies the choices $b(\alpha)$ and
$x(\alpha)$. The product law with errors in $T[2]$ and the
commutativity of $T$ are used only through `compareProducts`. The
equivariance $r(g\alpha)g=g\,r(\alpha)$ gives the factorization
$x\,r(b(\alpha))=r(\alpha)x$ of the reflection comparison. The identity
$f_a(s)=n(r(a))$ for $a\in D$ is substituted there. Compatibility of
the whole homomorphisms between simple roots gives $F=f$ on $D$ and the
transport identity. The element $s\in\mathrm{SL}_2(\mathbf C)$ is
arbitrary.
