# The twist at a rational endoscopic point

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.7, p. 11, define the twisted space over the endoscopic group
by a contracted product. They also point out that it can have no rational
point. `EndoscopicTwistStatement` draws out a consequence when a rational
point is given.

Let $k/F$ be Galois with $k$ algebraically closed. Take affine group
schemes $G,H$ over $F$, with $H_k$ smooth, a split pinning of $G_k$,
an automorphism of $G$ over $F$ and a homomorphism of geometric centres.
Suppose `S.IsInduced` holds for this homomorphism. For any fixed point $x$
of the descended action on the product there exists a twisted space on
the fixed points satisfying `S.Restricts`. There is a unique automorphism
$\beta$ of $H$ over $F$ satisfying `S.AtPoint x`.

* In every representative $(g,e)$ of $x$, the base change of $\beta$ is
  the group-scheme automorphism $\operatorname{Int}(g)$.
* On geometric points $\beta$ acts by the adjoint of $x$. The left chart
  $h\mapsto h x$ intertwines the ordinary Galois action on $H(k)$ with
  descent on the contracted product.
* For every twisted space satisfying `S.Restricts`, its adjoint at $x$
  is the induced automorphism on $H(F)$.

The inner formula comes from the two product actions. Changes of
representative act through the centre, so fixing the class makes this
formula invariant under Galois conjugation. The assertion concerns an
algebraic automorphism over $F$ even when the representative $g$ is
only defined over $k$.
