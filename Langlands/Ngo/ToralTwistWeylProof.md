# Descent of the Weyl group and its action on the Cartan

`Langlands.Ngo.toralTwistWeyl` proves `ToralTwistWeylStatement`. It realizes
the finite étale group and action in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), [§1.3.3, printed p. 11](https://doi.org/10.1007/s10240-010-0026-7).
The statement allows any discrete group acting on the root datum and any
base scheme over the given commutative ring. The root set is finite. There
is no restriction on the characteristic for this construction.

## The finite étale scheme

Write $W$ for the Weyl group, $D$ for the acting group and $\rho$ for
the right torsor. By `finite_weylGroup` we can form `ConstantFinite.group`
over the base $S$. The homomorphism `weylAction a` permutes its summands.
The map attached to $d$ sends the summand labelled $w$ to the one labelled
$\mathrm{weylAction}(a,d)(w)$. This gives a left action on the scheme.
Since the constant scheme is finite over $S$, it is affine over $S$, so
`affineTwist` supplies a scheme with natural charts in every frame.

`TwistedSpace.property` transfers finiteness and étaleness to this scheme.
The disjoint union of an étale cover admitting frames is surjective étale
over $S$. After base change to that union, Zariski locality on the target
reduces the assertion to the summands. On each summand `chartIso` identifies
the pullback with the pullback of the original constant scheme. Descent
along the surjective étale map concludes the argument for each property.

## Operations in a common frame

`TwistedSpace.product` puts the two charts in the same frame. The transition
is then the diagonal action. Applying `twistMap` to this product gives
`descendBinary`, with a formula for every pair of test points. In
`descendGroup` this gives multiplication. The unit descends from the
unchanged terminal object and inversion descends as a unary map. The
permutation of summands respects all three operations because it comes
from a group automorphism. For multiplication this is checked on each
pair of summands by `ConstantFinite.component_ext` and `point_ext`.

To verify an equality of morphisms, `EtaleRightTorsor.hom_ext` allows
restriction to tests with a frame. Each input point then has coordinates
in that frame, by surjectivity of the corresponding chart. In these
coordinates the two unit laws, associativity and the two inverse laws
are the ordinary group identities on points of the split group scheme.
The multiplication formula makes each chart a group isomorphism.
This argument allows the label of a section to vary across a disconnected
test scheme.

## The action

Let $t$ be the Cartan transport homomorphism after base change along $f$.
The split action comes from `ConstantFinite.extend` applied to the maps
$t(w)$ on the copies of the split Cartan. The unit and multiplication
laws follow from the homomorphism property of $t$. For a frame change by
$d$, `weylAction_val` gives

$$
t\bigl(a(d) w a(d)^{-1}\bigr)\,t(a(d)) = t(a(d))\,t(w).
$$

This proves equivariance on the $w$-summand, hence on the entire product.
`TwistedSpace.descendAction` descends the morphism and checks both action
laws in common frames using the multiplicative charts. Evaluating the
descended formula at a constant section labelled $w$ recovers precisely
the pullback of `toralSpaceTransport` for `w.val` on the specified
`ToralTwist.space`.
