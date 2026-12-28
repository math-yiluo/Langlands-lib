# Inserting a pair in a tempered packet

`InitialInsertionStatement` gives the [weighted induction identity](InitialTableLine.md)
for two good tempered occurrences $x,y$. This is a derived step in the packet
and sign comparisons for AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3,
printed pp. 122–129.

Take a presentation of the target with residual key that of $x$. Assume that
labels distinguish distinct blocks on each occurring key, that retained labels
agree, and that the multiset of new labels consists of two copies of $(b,1)$.
Require compatibility of the packet induction at the tempered target, the
actual constituent vectors of induction by the table segment at $(b,1)$,
and an identification of the inducing models at a listed Levi as in
[StarPresentationCounts](StarPresentationCounts.md).

Given `StarPresentationCountsStatement` and
[StarPairMultiplicityStatement](StarPairMultiplicity.md), the conclusion
`InitialTableLine.Addition` includes a map $q$ of full component groups
preserving the old generators. For every source component $c$, it gives
$$
 \sum_j \langle c,x_j\rangle A_b[x_j]
   = \sum_k \langle q(c),y_k\rangle [y_k]
$$
in the complex vector space on the ambient irreducible classes. The
indices on either side run through all occurrences at that key. A
rank-one GL factor over the split degree-zero group is excluded by the
boundary clause of `Presentation` and needs a separate argument.
