# Frames under a change of parameter

`reindex_section_frame` proves the base change property needed to compare
the induction functors in `SectionGerbeCoherenceStatement`. A frame map
over \(Y\) pulls back along every \(f:X\to Y\) over \(C\) to a frame map
for the restricted torsor and quotient object.

First project the inclusion of the section stabilizer to \(G\). It is
the projection to the universal stabilizer followed by its group
coordinate. The comparison isomorphisms for iterated pullbacks preserve
this coordinate. Consequently acting via the subgroup and restricting
the acting group agree on points. Under the pullback adjunction the
torsor action is the original one evaluated on these points, which
proves equivariance. For the frame equation, project the restricted
quotient map and the orbit point to \(R\). Their values agree by the
original frame equation and the equality of the two maps to \(C\).
Both have the required projection to \(X\), so they are equal.
