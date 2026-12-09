# A reversal-shuffle comparison with one active interval

`DiscreteSeriesPointIntervalShuffleStatement` concerns a refinement of a coarse
parabolic over \(\mathbb R\) or \(\mathbb C\) from irreducible admissible
discrete series in all fine blocks, including the fine blocks of spectators.
A square of regular normalized intertwiners compares two paths on one
distinguished coarse block. At every
other block the two permutations on the comparison path are identities. The
two flattened normalized values, for the product on the original fine data and
the last arrow on the permuted fine data, have equal ranges if the first
comparison arrow is onto or the range of its last arrow has an injective
realization by an irreducible induced module.

The result is a consequence of `normalizedValue_range_eq_of_reversalShuffle`
on the distinguished block and `normalizedValue_one` on the other blocks.
Equality of the permutation products identifies the two families of target
blocks and parameters under the common coarse parameter.
`discreteSeriesSpectatorShuffle` then lifts the inner range equalities to the
flattened inductions. This is the range comparison needed when a local exchange
in the proof of Mœglin and Waldspurger's Lemma I.8(ii) occurs within a contiguous
group of fine blocks, as in the insertion of a new block on pp. 637–638 of
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), 605–674.
