# Range propagation for suffix extraction

`DiscreteSeriesSuffixRangeStepStatement` applies over ℝ and ℂ to fine data
formed from irreducible admissible discrete series blocks. The real parts
of the fine exponents are weakly decreasing. Fix a segment and a position
in it. The old suffix consists of all later entries, and the enlarged suffix
also includes the entry at the fixed position.

`DiscreteSeriesSuffixRangeAt` asserts regularity of two normalized values
and equality of their images as functions on the ambient general linear
group. The first operator extracts a suffix from the fine source. The second
reverses that suffix starting from the same data with the opposite suffix
order. The step assumes this invariant for the old suffix and proves it
for the enlarged suffix under `DiscreteSeriesEndpointPairIrreducibilityFor`.

The cocycle factors the new extraction through the old one. The old range
equality replaces its image by the image of the old reversal before applying
the transition to the enlarged suffix. The suffix permutation identities
give a second factorization of this composite through a prefix exchange
followed by the final range comparison. Every inversion of the prefix
exchange has equal real exponents. The normalized value of that exchange
is surjective by the normalized cocycle and inversion holomorphy for the
exchange and its inverse. The prefix exchange therefore drops out of the
range computation. The endpoint comparison identifies the remaining image
with the range of reversal at the enlarged suffix position.

This is the range induction step from Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), Lemma I.8(ii), printed pp. 637–638. The endpoint pair
irreducibility hypothesis is the sufficient case of the unlinked criterion
from §I.7 used in the final exchange.
