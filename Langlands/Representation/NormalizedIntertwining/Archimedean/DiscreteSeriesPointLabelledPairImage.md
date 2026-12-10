# Pair reversal on a labelled decreasing source

`DiscreteSeriesLabelledPairImageStatement` applies over \(\mathbb R\) and
\(\mathbb C\), assuming `DiscreteSeriesEndpointPairIrreducibilityFor` for the
chosen field and its parameter system. For the given pair with centers \(x_i\)
and lengths \(k_i+1\), require failure of `SegmentEndpointsSeparated` at the two
intervals with endpoints \(\operatorname{Re}(x_i)-k_i/2\) and
\(\operatorname{Re}(x_i)+k_i/2\).

The inducing blocks are irreducible admissible discrete series, and the real
parts of the fine source exponents are weakly decreasing. The labelling
identifies source block ranks, representations and exponents with the segment
data. The target positions reverse each segment. A regular normalized value
with these data has irreducible image.

This is a form of the pair comparison for the reordering in Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de l'École
Normale Supérieure 22 (1989), Lemma I.8(ii), printed pp. 634–638. The labels
construct a permutation from the source order to the consecutive segment
order. Label transport identifies the inducing data with those in
`DiscreteSeriesPairImageFor`. The permutation on the labelled source is the
product of that permutation with the reversal, applied in that order. The
irreducible-image conclusion transports along the inducing data equalities.
