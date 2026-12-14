# Leading coordinates in the mirror Verma quotient

`vermaCoordinate` pulls a PBW coordinate of the mirror Verma quotient back to the enveloping algebra. `vermaCoordinate_word` computes this coordinate when the total degree of the requested exponent vector is at least the word length. It is one precisely when the vector records all the letter counts, and zero otherwise.

For an ordered word the Verma projection kills a monomial containing a positive letter and replaces zero-weight letters by scalars. The remaining exponent vector is bounded coordinatewise by the original one. Under the degree inequality it can match the requested vector only if all counts already agree. For general words use induction in shortlex order. Swapping an adjacent inversion preserves the counts, and the commutator terms are shorter, so their requested coordinates vanish.

`vermaCoordinate_action` appends one basis letter to the ordered word. The mirror action is negative right multiplication. Thus at strictly higher degree the only possible nonzero coordinate is minus one at the exponent vector obtained by adding that letter.
