# Finiteness of the Levi types of Harris positive coinvariant quotients

`HarrisWittLeviType` packages a simple finite-dimensional complex Lie
representation of the split centralizer. For a fixed scalar action of
the centre of the full enveloping algebra, `exists_harrisWittLeviTypeCover`
gives a finite set of such types. Each irreducible Harris matrix module
with this centre action has a surjective linear map to one of the
representatives. The map intertwines the Levi actions and kills the
images of the positive split algebra.

The proof first takes a simple Levi quotient of the positive
coinvariants. It chooses a highest functional for the regular
diagonal grading on this finite-dimensional quotient. Its pullback
to the original module kills all positive regular eigenspaces: the
split-positive summand dies in the coinvariants, and the positive
Levi summand is killed by the highest functional. The full parabolic
centre congruence thus forces the Cartan character of the functional
to lie in the fibre over the specified scalar action.

The regular Cartan centre projection is finite, so this fibre has
only finitely many characters. A matching character gives an
isomorphism of the simple finite-dimensional Levi representations by
`exists_equiv_of_matchingHighestWeightFunctionals`. Choosing a
representative for each occurring character gives the finite family.
