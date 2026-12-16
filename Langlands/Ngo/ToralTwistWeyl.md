# The twisted Weyl group and its action

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §1.3.3, printed p. 11 describes the finite étale group scheme
obtained by twisting the Weyl group and its action on the twisted Cartan.
Here the acting group `D` may be any group acting on the root datum, and
the base may be any scheme over a commutative ring. The Weyl group is
finite by `finite_weylGroup` when the root set is finite.

For `A : ToralTwist f ρ a`, the type `A.Weyl` consists of a finite étale
group scheme, isomorphisms on points with the constant Weyl group scheme
in every frame, and an action on `A.space.bundle`. The chart goes from
split points to twisted points. It respects restriction. Changing the
frame on the right by a constant `d` sends the label `w` to its conjugate
by `a d`, as in `weylAction`. Translation by `w` on the left in the chart
is the pullback of `toralSpaceTransport` for `w.val`.
`ToralTwistWeylStatement` asserts existence of this data.

Given this data, `ToralTwist.Weyl.point_cover` proves that translation
by a constant label preserves the cover. It uses the square for the
split quotient and the triviality of the Weyl action on its target.
`act_cover` then proves the equality on all test schemes. After passing
to a frame, it suffices to evaluate the two maps on the product of the
constant group with the test. The product is a coproduct indexed by Weyl
elements, so `ConstantFinite.component_ext` applies the first equality
on each summand. Pulling back along the graph of the chosen group point
gives the required equality. Finally `invariant` evaluates this result
at the two projections to give the identity of morphisms over the base.
The quotient universal property and simple transitivity over the regular
open require further arguments.
