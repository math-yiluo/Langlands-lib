# Common ranks for the segment and transfer calculations

`StarFamilyGeometryStatement` isolates geometric inputs shared by two steps of the calculation in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176. This is a derived reduction for a packet table. The set of labels used in the calculation is specified by a predicate `use`.

Fix the tower, the rank and segment attachment laws, and a single field automorphism with continuous inverse and continuous forward map. Its reflected actions at the different ranks are denoted by \(a_\rho\). At each used label `Rank` asks for positions of the singleton segment, admissibility of the indicated Jacquet modules of the table representations, and a Levi with the support positions for every residual group. Both kinds of positions use \(a_\rho\).

* For a used label and a length \(d\ge 2\), assume that the attached class at that rank is preserved under pullback by \(a_\rho\). Supply the segment positions at lengths \(\ell>1\) in \([d-2,d]\) and the presentation comparisons of `StarFamilyPositions.Presentations`. The conclusion is `StarFamilyLevi.Models` for this occurrence and segment.
* For a shortening, `Transfer` supplies the splitting for every projected index and a set of auxiliary cases closed under the indicated one-copy splittings. In each case with more than one copy it requires a used label, length at least two, and a determinant-preserving choice of output for each index supported on exactly one of the copies. Under these assumptions one obtains `OrbitRow` for the shortening.

The second conclusion keeps the splitting hypotheses explicit. It needs no invariance of the attached class under reflection at the auxiliary labels.
