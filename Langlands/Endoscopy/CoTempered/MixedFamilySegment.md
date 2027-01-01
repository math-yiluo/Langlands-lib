# Specified Jacquet columns at a common degree bound

`MixedFamilySegmentStatement` is an internal form of the pair calculation for AGIKMS §7.6, step (c), p. 132. The scalar induction ranges over all smaller degrees. Its degree cutoff $N$ need not be attained in the classical family of the chosen occurrence $σ$. In particular, a comparison requiring that the ambient group be in that family would restrict the induction range.

Assume the pair multiplicity and column theorems. Work with a packet table with compatible operators on tempered keys of degree at most $N$, a Jacquet table, and a scope consisting exactly of the family of $σ$ with the same degree parity. Assume the label dimension equals the group degree and all table occurrences have degree at most $N$.

* Presentations realizing an operator with a prescribed multiset of added labels at every source with room give the corresponding bounded restriction law.
* Fix a line and length and four operators satisfying the pair derivative identity, with nonzero short columns. Assume the ordinary bounded segment exists, the full pair can be raised throughout the available range, shortening satisfies `StarPairShortening.Short`, and every occurrence with at least two copies has a lowering presentation for the full operator. Then there is a segment with exactly the specified operators, label dimension as weight and $N$ as cap. The shortened coefficients are at most one whenever the shortened pair fits.

The ordinary segment supplies the first derivative and cuspidal laws. No identification of its four operators with the prescribed ones is required. The split plane uses the packet sum comparison in `Short`.
