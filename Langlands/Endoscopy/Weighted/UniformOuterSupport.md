# Uniform support modulo the neutral centralizer of a twisted semisimple point

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ a
connected reductive group over $F$ with affine, locally finite type
structure map. Use the rational chart of the twisted space associated
to an automorphism $\theta$ of finite geometric outer order. Fix a
semisimple point $s$ with `SemisimpleModel` $m$. Write $H$ for the
rational points of the neutral component of the centralizer, viewed in
$G(F)$ via the inclusion of $m$.

Suppose $u\in G(F)$ satisfies $u s=s\theta(u)$ and the identity belongs
to the closure of its ordinary $G(F)$-conjugacy class in the local field
topology. `UniformOuterSupportStatement` asserts that for any compact
$K\subset G(F)$ there are a compact $T\subset H\backslash G(F)$ and a
neighborhood of $u$ such that, for every $v$ in the neighborhood with
$v s=s\theta(v)$,
$$
  g^{-1}v s\theta(g)\in K\quad\Longrightarrow\quad Hg\in T.
$$
The variable $v$ may lie in the full centralizer. The quotient in the
conclusion uses the neutral component. The closure hypothesis is explicit
and only concerns the limiting point $u$.

## Role in descent

This is a derived support lemma for the passage to centralizer integrals
in Arthur, *The local behaviour of weighted orbital integrals*, §6
(6.1)–(6.2), pp. 250–251, with the deformation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. For a moving unit one can take $K$ to be the compact twisted
coset and let $v$ approach $u$ along general-position shifts.

The algebraic motivation is to implement $\operatorname{Int}(s)\theta$
by a semisimple matrix $S$ in a representation $\tau$ proper in matrix
coordinates. The chart $x\mapsto\tau(xs^{-1})S$ intertwines twisted
and ordinary conjugation. The closure hypothesis forces $\tau(u)-1$ to
be nilpotent by continuity and conjugation invariance of characteristic
coefficients. As $\tau(u)$ commutes with $S$, the image of $us$ differs
from $S$ by a commuting nilpotent. Recovery of the fixed matrix near this
point, together with properness of the orbit map at $s$, explains why a
single compact set suffices. This module states the result without proof.
