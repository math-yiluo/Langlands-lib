# The split-plane sum from packet addition

`StarHeadPlaneStatement` treats the exceptional interior in `StarHeadPacket`. This is an internal step in the paired induction calculation for AGIKMS §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176. In a length-three segment on a rank-one cuspidal line, the interior is a single untwisted character. Inducing from the split even group of rank zero then reaches the split plane, where `Presentation` excludes a single line.

Let $D$ be Jacquet data, $T$ a Jacquet table and $R$ an initial tower system for $D$. Fix an occurrence $x$ on the split even group of rank zero and a label $\rho$ of rank one. Assume that $R.A(\rho)$ counts the actual Jordan–Hölder multiplicities of induction by $D.\mathrm{seg}(\rho,1)$, and that `InitialTableLine.Addition` holds from $x$ to some occurrence. This last hypothesis includes both the change of parameter and the weighted packet identity.

Take any GL model $Q$ whose rank equals that of $\rho$ and which, after that identification, is equivalent to $D.\mathrm{seg}(\rho,1)$. For each occurrence over the key of $x$, assume the induction of $Q$ with its irreducible label at some listed Levi is admissible and of finite length.

Then `StarHeadPacket.PlaneSum` holds for $Q$ at $x$. There is a split-plane occurrence with parameter two copies of $(\rho,1)$, and a single listed Levi at which the sum of the constituent vectors for the source occurrences equals the unweighted vector of the target packet, with occurrences counted separately. This criterion requires the packet addition only at the source in question.
