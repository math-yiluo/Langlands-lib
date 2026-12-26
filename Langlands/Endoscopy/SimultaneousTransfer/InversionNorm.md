# Geometric matching for inversion on the multiplicative group

`Inversion.normData` specializes the norm coordinates of `GeometricNorm` to
$G=\mathbf G_m$ with the inversion twist, $H=1$ with the identity twist,
and unit origins on both sides. The base field $F$ has characteristic zero.
This is the torus quotient in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.8, pp. 11–12 and I.1.10, pp. 13–14,
with the twist determinant of I.2.4, p. 35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The split inversion specialization and its endoscopic groups are described
in `Inversion.md`.

## Pinnings and quotient

For a split torus presented by an isomorphism onto the whole group,
`torusPinning` uses the group as its maximal torus. The root datum
constructed at that inclusion has empty root index since the group is
commutative. The root vector conditions of `pinnedAut` are then vacuous.
Over $\bar F$ we use the split torus identified with the geometric source
by the base change isomorphism of $\mathbf G_m$. The formula for inversion
on points over every test scheme commutes with base change. Consequently
`inverse_square` intertwines the two automorphisms in these coordinates.
The target pinning uses the base change of the rank-zero torus itself.

The torus morphism to the target is unique and onto on geometric points.
Its kernel is the image of $1-a$ for $a(s)=s^{-1}$, since every geometric
unit $t$ has a square root $s$ and $s a(s)^{-1}=t$. This argument only
uses square roots over the algebraic closure. In the Weyl compatibility
condition one may lift the unique target action by the source identity.
The moving determinant is $2$ by `Inversion.movingDet_eq` applied at the
unit over $\bar F$, so the value $2$ in $F$ gives the required descent.

## Matching

`chart_related` uses the inverse image of the given geometric source point
under the torus isomorphism and unit conjugators. The resulting target
is forced by uniqueness. In particular `norm_related` holds for every pair
of rational points. For `norm_strong` the source unit gives a strongly
regular witness by base change of its regular model. This describes one
geometric matching class and leaves the distinct rational square classes
in that class intact.
