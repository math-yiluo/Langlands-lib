# The two family comparisons including the split plane

`StarFamilyAssemblyStatement` is a sufficient criterion for the geometric comparisons in the Jacquet calculation of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §§7.2–7.5, especially pp. 123–124 and 131–132, and Appendix C, pp. 166–176. The plane occurs when deleting both ends of a length-three segment on a rank-one line. The remaining line can be induced from the split group of rank zero to the split group of rank one.

Fix the component tempered and spectral inputs on the local system, the bounded pairing bijections and trivial endpoint, the catalogs, packet coordinates, determinants, compatible labels, regularity and even actions. The Jacquet data on the bounded table satisfy segment attachment with positive ranks and uniqueness up to equivalence, the tower and sign conditions, finite series and agreement of ranks with the Weil basis.

`StarFamilyAssembly.Rows` uses one field automorphism with continuous forward and inverse maps and one predicate on the set of labels. At the labels it selects, give the singleton positions, Jacquet admissibility and support positions of `StarFamilyGeometry.Rank`. For the shortenings under consideration, give the recursive splittings of `StarFamilyGeometry.Transfer`. At every present block of length \(d\ge 2\) the label must be selected. Require stability of its attached class under reflected pullback and the remaining positions for lengths in \([d-2,d]\) greater than one.

`Linear` supplies the ordinary presentation charts for the full segment and any positive interior, together with the full segment's last tensor coordinates at the specified multiplicity-two presentations. At rank one and length three, `InitialPairPackets.Binary` supplies the exceptional Levi and principal torus comparisons, including the line in the singleton model.

These hypotheses imply `OrbitRow` for the indicated shortenings and `StarFamilyLevi.Models` at each present block of length at least two. No table of top derivatives or packet addition at the plane is among the hypotheses.
