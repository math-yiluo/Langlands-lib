# Pointed enumeration of projected classes

For a component over a characteristic zero field, `Classes` is the quotient
of the simply connected cocycles by `Frame.SameImage`. This is the relation
needed to index the components of a pure family. `enumeration` chooses a
representative in each fibre of the quotient and uses the constant unit
cocycle in the neutral fibre. Equality in the quotient proves existence and
uniqueness of the index of any cocycle.

For a component of a number field, `finite_classes` proves that these
quotients are finite over all completions.

* At a finite place, `finiteCocycle` realizes a Galois cocycle on a finite
  Galois cover. Apply `localSimplyConnectedCocycleVanishing`, refine the
  trivialization to the algebraic closure, and evaluate it on each Galois
  automorphism. This proves neutrality even before projection, so
  `finitePlace_subsingleton` follows.
* At a complex place the field is algebraically closed. Every automorphism
  over the base is the identity and the cocycle equation forces the value
  there to be one.
* At a real place use a field isomorphism to the reals. The induced map of
  algebraic closures is invertible by integrality and algebraic closedness.
  Lifting automorphisms through the normal extension shows that restriction
  on Galois groups is surjective. A witness for equality of projected classes
  therefore pulls back along the inverse map of closures. Restriction embeds
  the projected quotient into the real fixed classes for the identity
  automorphism, which are finite by `Langlands.Endoscopy.MW.realImageFinite`.
