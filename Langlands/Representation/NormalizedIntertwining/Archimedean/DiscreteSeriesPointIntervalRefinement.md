# Refining an interval with singleton spectators

Group a nonempty interval of fine blocks into a single coarse block and
leave each position outside the interval as a singleton. The grouped
block has rank equal to the sum of the fine ranks on the interval.
`DiscreteSeriesPointIntervalRefinementStatement` shows that flattening
recovers the original fine shape and that a permutation fixing the
spectators is the flattening of its inner restrictions.

The proof uses the consecutive numbering of the inner positions. A
permutation fixing the spectators preserves the interval by
injectivity. Its restriction to the interval and the identity
restrictions on the spectators recover the permutation on every
label. `intervalRefinement_inducingData` also recovers the fine inducing
blocks and exponents over either archimedean field. For a chosen coarse
parameter, the inner exponent is the fine exponent minus the coarse
one, so flattening restores the exponent on each label.

This is the block geometry for isolating the local exchanges in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales
scientifiques de l’École Normale Supérieure 22 (1989), Lemma I.8(ii),
printed pp. 636–638. The refinement allows arbitrary fine ranks and
arbitrary data on the grouped interval.
