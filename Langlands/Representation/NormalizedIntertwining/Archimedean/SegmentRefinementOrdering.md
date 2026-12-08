# Ordering the copies and factors of refined segments

A refined block has a label consisting of a coarse segment, a discrete factor and a
copy. `copyLabel` reads that label in the flattened order of the permuted coarse
blocks. `groupedPosition` numbers the same labels by coarse segment, factor and copy.
The permutation `toGrouped` therefore collects the repeated copies of each factor
into one consecutive segment. The order comparison is the lexicographic order of
these three indices.

This is the permutation denoted `v` in Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, §I.11, printed p. 642, composed with the return from a permuted coarse
order when the coarse permutation is nontrivial.
