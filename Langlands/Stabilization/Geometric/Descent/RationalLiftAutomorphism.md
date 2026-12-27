# Rational lifts act by algebraic automorphisms

This is an internal comparison for the invariant descent sum of Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–13, (1.4). It identifies the rational symmetries relevant to transporting measured classes as in *A stable trace formula I. General expansions*, §1, pp. 18–19, (1.4).

`localizedEnd` applies a component endomorphism over the number field to the tuple of local points at a finite set of places. At each place it uses base change followed by the specified component identifications.

Suppose a rational ambient point restricts to a lift of the centralizer of the projected semisimple element at a nonempty set of places. `GlobalDescendant.exists_conjugation` obtains a rational central multiplier and hence membership in the preimage of the centralizer. That preimage normalizes the subgroup represented by the descendant inclusion. Composing the inclusion with conjugation therefore gives a second representation of the same subgroup functor. The resulting isomorphism acts on the descendant by ambient conjugation.

`GlobalDescendant.localizedEnd_eq` compares the action with `LocalDescendant.liftAut` under the localization hypothesis. After inclusion this follows place by place from compatibility of base change with composition and inner automorphisms. For an invariant term the archimedean places give nonemptiness. Cancelling the inclusion and using centrality shows that the automorphism fixes the embedded central torus pointwise. `InvariantTerm.rational_liftAut` combines these conclusions. It imposes no quasi-split hypothesis and makes no assertion of invariance for an arbitrary coefficient function.
