# The endoscopic space on geometric points

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.7, pp. 10–11, use the central restriction of the endoscopic
torus map to form the endoscopic twisted space. `EndoscopicSpaceStatement`
performs this step on geometric points, starting with the central restriction.

Let $k/F$ be an algebraically closed extension, $G$ an affine group scheme
locally of finite type with split pinning over $k$, and $α$ its given
$F$-automorphism. For another group scheme $H$ over $F$, suppose
$$ξ:Z(G(k))\longrightarrow Z(H(k))$$
is equivariant for field automorphisms over $F$ and satisfies $ξ(α z)=ξ(z)$.
Here `SpaceGroup` uses rational points of the indicated base change.
The assertion does not require $H$ to be quasi-split. In the endoscopic
application it is the quasi-split group and $ξ$ is supplied by the torus map.
The construction of that map is outside this statement.

`EndoscopicSpace` packages the following data. `IsInduced` specifies their
relationship to $ξ$ and the original twist.

* The central map factors through $Z(G(k))/(1-α)Z(G(k))$. This group acts
  on the geometric twisted centre by left translation on pinned origins,
  with their classes carrying the corrected Galois permutations of
  `ActsOnCentre`.
* `Points` is the contracted product of $H(k)$ with this twisted centre.
  Its two simply transitive actions multiply the group entry. At $[g,e]$
  the adjoint action is conjugation by $g$.
* The diagonal action on the quotient uses the ordinary field action on
  $H(k)$ and the corrected action on origin classes. It respects both
  group actions. `Fixed` selects the fixed points. Writing $σ e=z_σ e$
  with $z_σ$ in the coinvariants, $[g,e]$ belongs to the fixed locus
  exactly when $σ(g) ξ_Z(z_σ)=g$ for all $σ$, with $ξ_Z$ the factored map.

For an algebraic closure in characteristic zero this is the geometric
fixed-point description. It allows the empty locus of I.1.7(2). The
statement concerns actions on points and makes no assertion of effective
scheme descent for this quotient.
