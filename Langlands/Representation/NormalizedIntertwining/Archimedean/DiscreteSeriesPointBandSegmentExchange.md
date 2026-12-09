# Range comparison for exchanging a band with a decreasing segment

`DiscreteSeriesOrderedBandSegmentExchangeStatement` compares two paths of
normalized values for irreducible admissible discrete series blocks over ℝ
and ℂ. The right segment is decreasing in real part, and each left-band
exponent has real part at least as large as every real part in the segment.
Under `BandSegmentLocalRangeAt`, reversing the right segment and then
exchanging the intervals gives the same range as reversing the segment at its
new position. The ranges are viewed as sets of functions on the ambient
general linear group.

The local condition is `AdjacentSegmentLocalRangeAt` for each singleton after
the entries to its right in the band have crossed the segment. It requires
surjectivity of the inner exchange or an injective irreducible induced
realization of the inner comparison reversal range.

The proof peels off the rightmost singleton and uses the order hypotheses for
that crossing and for the remaining band. Nonnegative inversion differences
give the intermediate regular values. The permutation identity relating the
two singleton paths identifies their target orders, so the remaining shuffle
maps their equal ranges onto equal ranges. The normalized cocycle identifies
the composition of the two shuffles with the full band exchange. For the
empty band the exchange is the identity permutation and the cocycle gives the
comparison directly.

This iterates the singleton range comparison in the final suffix insertion
exchange of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales
scientifiques de l'École Normale Supérieure 22 (1989), Lemma I.8(ii), printed
pp. 637–638.
