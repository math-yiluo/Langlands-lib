# The universal crossed homomorphism of a cocycle extension

Write $E$ for the extension of a finite group $G$ by the abelian group $A$
from a normalized two-cocycle $c$, with multiplication
$(a,g)(b,h)=(a\,g(b)c(g,h),gh)$. Write $S$ for the associated
[splitting module](CocycleSplittingExtension.md). This module derives the
universal property of $S$ directly from its coordinates. It applies before
taking coinvariants in the [abelianization comparison](CocycleSplittingAbelianization.md).

`symbol` sends $(a,g)$ to $(a,e_g)$, writing the first coordinate additively
and using $e_g=\delta_{g^{-1}}-\delta_1$. `symbol_mul` proves the crossed
identity
$$
 u(xy)=u(x)+\bar x\,u(y),\qquad \bar x\in G,
$$
by the action formulas $g e_h=e_{gh}-e_g$ and
$\mathrm{twist}(g,e_h)=c(g,h)$. `symbol_expansion` writes $(a,v)$ as
$u(a,1)+\sum_g v(g)u(1,g^{-1})$. Hence `symbol_ext` tests equality of
linear maps on these elements.

Given operators $L_g$ on an integral module $B$ with $L_1=1$ and a function
$z:E\to B$ satisfying $z(xy)=z(x)+L_{\bar x}z(y)$,
`existsUnique_symbol_lift` produces the unique linear map $f:S\to B$ with
$f(u(x))=z(x)$ and $f(gv)=L_g f(v)$. The restriction to $A$ is additive,
so the expansion formula with $z$ in place of $u$ defines a linear map.
It gives the prescribed values by factoring $(a,g)$ as $(a,1)(1,g)$ and
using $z(1)=0$. The crossed identities for $u$ and $z$ show equivariance
on each symbol, and `symbol_ext` extends it to the whole module.
