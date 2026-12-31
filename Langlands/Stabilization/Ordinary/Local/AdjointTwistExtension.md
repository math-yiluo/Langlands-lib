# Transport of a marked twist to a new ground field

Arthur, *A stable trace formula III*, §7, pp. 98–100, uses copies of a
local extension to transport local inner twists in (7.4). The scalar
extension in `AdjointTwistExtensionStatement` applies to any extension
$L/F$ of characteristic-zero fields. In particular it applies to the
isomorphisms of completions used for such copies.

Choose an $F$-embedding $\iota:\bar F\to\bar L$, inducing the restriction
$r:\Gamma_L\to\Gamma_F$. For a group $G$ over $F$, `extendTwistPoint`
is the map $u_G:G(\bar F)\to G_L(\bar L)$ induced by $\iota$, with the
point interpreted on the base change. Given a chart
$e:H_{\bar F}\to G_{\bar F}$, `extendTwistChart` pulls back the family
of isomorphisms corresponding to $e^{-1}$ along $\iota$, passes to the
groups over $L$, and inverts the resulting isomorphism to give
$l:(H_L)_{\bar L}\to (G_L)_{\bar L}$.

Let $q:G\to A$ be an adjoint quotient, $H$ connected reductive, and $e$
a chart realizing a twist by a locally constant cocycle $a$ with values
in $A(\bar F)$. Then $q_L$ is an adjoint quotient and $l$ realizes the
twist by a locally constant cocycle $b$ with
$b_\sigma=u_A(a_{r(\sigma)})$. In particular an identically trivial
cocycle stays identically trivial. On points $l u_H=u_G e$. If any two
maps $i:T\to G$ and $j:T\to H$ of group schemes over $F$ satisfy
$e j_{\bar F}=i_{\bar F}$, then $l (j_L)_{\bar L}=(i_L)_{\bar L}$.
This includes the markings by a maximal torus. The assertion follows
from functoriality of base change and the geometric conjugation formula
for the discrepancy of a twist.
