# A Jacquet comparison row from support geometry and principal tests

`StarSupportRowStatement` combines the derivative calculation with the ordinary and twisted endoscopic comparisons of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §7 and Appendix C, pp. 166–174. It separates the geometry at repeated blocks from the transfer calculations on the row.

Fix a packet table of a local system and a degree bound given by $G$. Assume the component tempered input and the table pairings at $G$, regular Haar measures in the bounded tempered even orthogonal cases and the bounded tempered determinant actions. Take segment realizations over a local field, the table tower and sign conditions, and actual Jacquet count operators. Let an occurrence within the bound have a block $(\rho,d)$ of length at least two. Fix a shortening $C$ within the same family.

`StarPrincipalRow.OrbitRow` requires a common set of principal cases. The outer splits use all copies of the selected block, each component vector and its projection under the shortening. For a case in the set with more than one copy, require the following.

* Its inducing rank is positive and its block length is at least two. Finite induction holds at this block. The support geometry holds for the reflection formed from a bicontinuous field automorphism followed by inverse transpose.
* Each component vector negative on exactly one of the selected copies admits a split using the same set of cases, with determinant preserved.

The splits retain the tensor matching, finite descent, concentration and endoscopic choices in `StarPrincipalRow.Split`. The principal cases include the twisted test calculations.

Under these assumptions there is a single recursive set of scalar data. For each component vector $x$, some two elements of that set occur in a Jacquet diagram for the two packets, the count matrix of $C$, the selected copies, $x$ and its prescribed projection. The scalar data may depend on $x$.
