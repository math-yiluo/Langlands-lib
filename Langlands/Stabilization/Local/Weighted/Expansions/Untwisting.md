# Untwisting on rational points

`UntwistingStatement` formalizes the fibre product argument in Mœglin–Waldspurger,
volume I, III.2.3, pp. 325–326, through consequences (1)–(3). It uses the
chart of the twisted space given by a rational point. In this chart the
left and right actions send $p$ to $gp\theta(x)$.

The initial `TwistExtension` has groups $G,H,T$ corresponding to
$G(F),H'(F),D'(F)$ in the proof. Its closed embedding $i$ has image
$\ker q$, and the image $t$ of the chosen point satisfies
$t i(g)=i(\theta(g))t$. The initial algebraic extension cited in III.2.3
from [79], §1.3 (6)–(7), and the descent using the induced centre are
inputs to this formulation. For the new torus one supplies a continuous
homomorphism $f:D\to T$ with the rational image specified using III.2.2
(pp. 322–325), namely
$$
f(D)=\{q(z)q(t)^n : z\in Z(H),\ n\in\mathbb Z\}.
$$
This is `GeneratedAt` for the initial extension. The Lean statement assumes
that $H$ and $D$ are topological groups, $T$ and $D$ are abelian, and
**both $T$ and $D$ are Hausdorff**. The first separation hypothesis makes
the pullback closed. The second makes the kernel of its projection to $D$
closed. Only a topology is needed on $G$ in addition to its group structure,
and $q$ and $f$ are continuous. The statement does not construct algebraic
groups or establish reductivity, quasi-splitness or the torus image lemma.

The new group is the closed subgroup `torusPullback` of $H\times D$
where $q(h)=f(y)$. The conclusion supplies an extension $B$ with embedding
$g\mapsto(i(g),1)$, projection to $D$ and a lift of $t$. Its `Untwists`
property gives surjectivity and generation in $D$, normality of the kernel,
and a closed embedding $j(p)=B.i(p)B.t$ onto the distinguished fibre with
the two required actions.

For each $p$, every element of the new group has the form
$j(p)^n z B.i(g)$ with $z$ central. It commutes with $j(p)$ exactly when
$g$ belongs to the twisted centralizer of $p$. The statement includes the
resulting conjugacy equivalence and a bijection on the full centralizer
quotients induced by the embedding. These are left coset spaces with the
centralizer acting on the left. No choice of Haar measures or comparison
of connected centralizers enters here.
