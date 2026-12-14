# Determining the comparison scalar by character padding

Fix a generic first representation. `UniformLeviComparisonScalar` asks that one scalar work for all generic second representations in a given rank. `HasLeviPaddingScalar` asks that a rank-one character with this scalar can be chosen so that its product with a given generic second representation is generic.

Suppose the common scalar in rank $a\geq 2$ is a positive real number $t$, and one generic representation of rank $a-1$ gives the comparison with scalar one. The argument refines the character padding of Shahidi's Lemma 5.2 and Proposition 5.3 by keeping track of the Haar normalization. For any proposed second representation choose an unramified character outside the union of the two finite exceptional sets for generic induction, one for that representation and one for the fixed predecessor. Cancelling the predecessor shows that the chosen character has scalar $t$.

Starting with one such character, successively form generic products with further characters chosen this way. Multiplication gives a generic product of rank $a$ with scalar $t^a$. At that rank uniqueness gives $t^a=t$. Positivity and $a\geq2$ imply $t=1$.

`rectangularComparison_of_uniformScalar_predecessor` now descends to every second rank at most $a$. Pad a given representation by a character in generic position, apply the comparison one rank higher, and cancel the character using the product equivalence. All three rectangles use the self-dual measure.
