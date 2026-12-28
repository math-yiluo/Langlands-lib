# Product and action squares on a rational fibre

Let $G$ be a group scheme over a $K$-scheme $S$ acting on $Y/S$. Let
$p:W\to G$ and $q:W\to Y$ present $W$ as the fibre product over $S$.
Write $m:W\to Y$ for the action evaluated on $(p,q)$. In the category
of schemes over the field $K$, `ActionFiberDiagramStatement` asserts
that both $(p,q)$ and $(p,m)$ exhibit the fibre product.

For a rational point $r$ of $S$, `actionFiberInclusion` is the projection
from a fibre to the total space viewed over $K$. The maps $h:G_r\to G$
and $t:Y_r\to Y$ so obtained form Cartesian squares with $r$. Let
$l:B\to G_r$ be any homomorphism of group schemes over $K$. If $u,x,z$
are points of $B,Y_r,W$ on a common test scheme over $K$ with
$p(z)=h(l(u))$ and $q(z)=t(x)$, then $m(z)=t(u\cdot x)$ for the
pullback action restricted along $l$.

This describes the diagrams needed to compare the action in Ngô, *Le
lemme fondamental pour les algèbres de Lie*, §7.4.2, printed p. 117,
with the restricted action used in Corollary 7.5.4, p. 124. The action
square comes from the shear isomorphism. The point formula expresses
compatibility of restriction with the adjunction for pullback.
