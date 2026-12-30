# Twisting the target of an L-embedding

`RetwistStatement` gives the central cocycle calculation in Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§3.2, p. 52, equation (3.2.1), with the changes of coordinates of
(2.6.2), p. 33. It is a result about the L-groups. It takes their
central cocycles as inputs.

Suppose the ordinary extensions of $W$ for the smaller and larger dual
groups have models `A` and `B` with total groups $E$ and $L$. These
three groups are topological groups. The centres have character modules
$N$ and $M$ with actions $\tau$ and $\rho$. Both extensions use the
same parameter map $q:W\to\Gamma$. An equivariant map $i:N\to M$
gives the dual map $i^*$ from the ambient centre to the smaller group's
centre, written `analyticPull i`.

Let $t$ be a cocycle for $\tau$ and let $f$ be a continuous homomorphism
from `CoveredLGroup A t` into $L$. The hypothesis `RespectsAmbientCenter`
requires a topological embedding over $W$ with
$f(\iota_A(i^*a))=\kappa_B(a)$, using the inclusions of the centres.
This expresses the centre inclusion used on p. 52.

For any cocycle $z$ for $\rho$, `addCentralTwist` is the cocycle
$p=t\,i^*z$. There is a unique continuous homomorphism
$$
g:\operatorname{CoveredLGroup}(A,p)\longrightarrow
  \operatorname{CoveredLGroup}(B,z)
$$
with the same underlying coordinates as $f$ (`SameLCoordinates`). It is
a topological embedding over $W$, with unchanged restriction to the dual
group and unchanged image in these coordinates. For (3.2.1) take the
central factors represented by $z_{H,G}(\partial x)^{-1}$ and
$z_G(\partial x_G)^{-1}$ for $t$ and $z$ respectively. Thus a map given
by (3.1.4) retains its formula after twisting both sides.

Suppose $c$ changes $t$ to $t'$ and $d$ changes $z$ to $z'$ in the sense
of `CoveredLGroup.IsTransition`. Then `productTransition` gives the
cochain $c\,i^*d$ from $p$ to $p'=t'i^*z'$. If the original embeddings
$f,f'$ satisfy $f'(\kappa_A(c(w))x)=f(x)$ over $w$, their twisted maps
satisfy $g'T=Ug$. Here $T$ and $U$ are topological group equivalences
with the specified translation formulas for $c\,i^*d$ and $d$. This is
compatibility in both variables of the system of twists, independently
of any choice of finite degree on the rational-point side.
