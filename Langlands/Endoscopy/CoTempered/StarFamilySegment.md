# Paired segments under a common degree bound

`StarFamilySegmentStatement` is a version of the paired comparison for a table containing several families. Its purpose is to supply the family spectrum used in `StarOddRestriction` for the argument of AGIKMS §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176. It is an internal sufficient criterion.

Fix a local system, one extension table, a degree bound $N$, labels and a good tempered occurrence $\sigma$. For each group $H$ in the same family as $\sigma$ with standard degree at most $N$, assume `PacketInput H` on this system. Assume that occurrences in `InFamily` have degree at most $N$ and that the sum of block ranks times lengths computes the standard degree of every occurrence in the table. `InFamily` retains both the family and degree parity. The extension and $N$ need not come from any particular member of that family.

Fix a label $\rho$ of positive rank and a length $d\ge 2$. Require segment attachment over a local field, the tower conditions on the listed Levis, finite induction at $(\rho,d)$, support geometry for the specified reflection, actual Jacquet operators and an injective occurrence code. Assume the four `PairDerivative` identities for the induction operators of the full segment, the two end deletions and the interior, with every column of the interior operator nonzero.

On the family spectrum require the full `Raise` presentations and the `Short` comparisons whenever the insertion fits under $N$. These give actual induction multiplicities and the prescribed change of good tempered labels. For the empty interior the column is unchanged, and for a line inserted above the split even group of rank zero the comparison is an unweighted packet sum. Require `PairTarget` at each occurrence with at least two copies of the block, including a linear endpoint projection at count two.

Then there is an `InitialBounded.Segment` for $(\rho,d)$ on the family spectrum of $\sigma$, with the original ambient Jacquet operators. The bound internal to this segment may be smaller than $N$.
