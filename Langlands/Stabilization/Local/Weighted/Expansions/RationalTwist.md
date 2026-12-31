# The rational extension for an inner twist

`RationalTwistStatement` connects the auxiliary group of
Mœglin–Waldspurger, vol. 1, III.2.3, printed pp. 325–326, to the rational
groups used in III.2.4, pp. 327–329. It applies to the following data
from `InnerUntwistingStatement`.

Let $p$ be prime and $F$ a finite extension of $\mathbf Q_p$. Use the
canonical affine point topologies. Take group schemes $G,A,H,D$ over $F$,
an adjoint quotient $m:G\to A$, a quasi-split $H$, a torus $D$, a closed
subgroup $i:G\to H$, and an fppf quotient $q:H\to D$ by the range of
$i$. Use the terminal object $R$ given by $F$ over itself. Fix $a\in A(F)$,
$d\in D(F)$, and a morphism $j:G\to H$ of schemes identifying $G$ with
the fibre of $q$ over $d$ by a pullback square. Suppose on every test
scheme $T$ over $F$ that

$$j(gx\,\theta_{a_T}(y))=i(g)j(x)i(y),$$

where $\theta_{a_T}$ is the inner action of the pullback of $a$. Suppose
also that every $u\in D(F)$ is $q(z)d^n$ with $z\in Z(H)(F)$ and
$n\in\mathbf Z$.

Then $Z(H)(F)=Z(H(F))$ and the automorphism $\theta_a$ fixes $Z(G(F))$
pointwise. The maps on rational points yield a `TwistExtension` with the
specified $i,q,j$ and base point $t$ over $d$. It satisfies `Untwists`,
including surjectivity, generation, normality, the closed fibre and its
covariance, the decompositions of the ambient group and the centralizers,
and the comparisons of conjugacy and of left cosets. The image of the
abstract centre under $q$ is open of finite index. Generation thus makes
the quotient finite cyclic with generator the class of $d$.
