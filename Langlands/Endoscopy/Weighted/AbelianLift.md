# Rational lifts and the character on the descended group

This is the abelianization calculation for the character in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4 (5), p. 154. It uses
the relation defining the endoscopic datum in *L’endoscopie tordue n’est
pas si tordue*, manuscript §1.3 (4)(a), pp. 8–9, and the torus version on
p. 32 following (6).

## The geometric representative

Let $S$ be the simply connected cover of the descended derived group, $A$
the geometric points of its stabilizer torus in the chosen coordinates,
and $V$ the geometric points of the corresponding torus of the descended
group. The abelianization complex $E$ has differential $A\to V$ induced
by the covering map $\pi$. `AbelianLift` records how to write the image
of a rational element $a$ on geometric points as $\pi(t_a)b_a$, with
$t_a\in S$ lifting the rational adjoint action and $b_a$ central in the
geometric group. The lifts are multiplicative modulo the center.

Write $z_a(\sigma)=t_a^{-1}\sigma(t_a)$ in stabilizer coordinates. Since
$\pi(t_a)b_a$ is rational, $d(z_a^{-1})=b_a^{-1}\sigma(b_a)$.
`cycle` gives the representative $(z_a^{-1},b_a)$. Set
$c=(t_a t_b)^{-1}t_{ab}$, which belongs to the center of $S$. Expanding
$z_{ab}$ and using centrality of $z_a$ gives
$z_{ab}=c^{-1}z_a z_b\sigma(c)$. Multiplying the two factorizations on
geometric points gives $b_a b_b=b_{ab}d(c)$. Thus `representative_mul`
shows that the product of the representatives differs from that of $ab$
by the boundary of $c$. `character` pairs with any dual cycle and uses
this boundary computation to prove multiplicativity.

## The projected Weil parameter

`toTwisted` maps $A$ into the kernel of the twisted differential and
sends $V$ to the identity. `fromTwisted` projects on the dual side,
sending the Weil cochain to the identity. In the endoscopic torus
relation the factor $t_w\hat\theta(t_w)^{-1}$ disappears under restriction
to fixed points. `projected_relation` therefore gives
$\bar s=\alpha(w)w(\bar s)$, where $\alpha$ is the projected central
cocycle and the action includes the Weyl correction. If the projected
adjoint element is $d^\vee(\bar s)$, then `dual_change` identifies the
projected dual cycle with $(\alpha,1)$ times the boundary of $\bar s$.

`character_eq_weight` uses adjointness of the two maps of complexes and
invariance under that boundary. The resulting pairing on $z_a^{-1}$
is the inverse of the [restricted character](TorusPairingCharacter.md)
on the class of $z_a$. When the restricted character is the Lie character,
this is precisely the [weight](OrbitComparison.md) for $a^{-1}X a$.
This identifies the weight with the character of the projected parameter
on the descended abelianization. The realization of the ambient twisting
character by the ambient pairing and its functorial restriction are
separate inputs to the application.
