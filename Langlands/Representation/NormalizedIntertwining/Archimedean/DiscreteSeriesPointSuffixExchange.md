# The final exchange in a suffix insertion

In the insertion of the head of a segment, write \(d\) for the cut at its
real exponent and \(c\) for the cut one unit above it. In the order after
the internal insertion, the band to be crossed occupies \([c,d-1)\) and
the enlarged segment occupies \([d-1,d+|\mathrm{chosen}|)\).
`DiscreteSeriesSuffixExchangeStatement` identifies the final permutation as the
exchange of these adjacent intervals. The exchange preserves order within each
interval and fixes all positions outside them.

The proof counts predecessors in the order after insertion to identify the
positions of the band and the enlarged segment. The inversion characterization
in `DiscreteSeriesPointSuffixInsertion` then agrees with that of the explicit
interval exchange. An inversion set determines a permutation of a finite
ordered set because it determines the order of every pair and hence the number
of predecessors of each position. The explicit exchange also factors into
successive exchanges with single entries on the left and conjugates the
reversal of the right interval to its reversal at the new position.

This is the permutation calculation for the last exchange in the insertion
argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales
scientifiques de l'École Normale Supérieure 22 (1989), Lemma I.8(ii),
printed pp. 637–638.
