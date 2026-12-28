# Moving representatives for finitely many orbits

`OrbitPiecesStatement` is a selection lemma for the ordinary Lie kernel
comparison used in AGIKMS, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, Appendix D.3. It allows a finite list of
matching points to contain several representatives of one rational orbit.

Let a group \(R\) act on a topological space \(V\). On a parameter space
\(\Omega\) with a topology and a measurable structure take sets
\(A_w\subset V\), each admitting a finite transversal for the orbits
meeting it, and distinguished points \(x_w\in A_w\). Suppose finitely many
continuous functions \(f_i\) are given, each active on a measurable set
\(U_i\). At every parameter the active values belong to \(A_w\) and meet
all the orbits meeting it. Assume it is measurable that two given indices
are active and represent the same orbit, and likewise that a given index
is active and represents the distinguished orbit.

Then `OrbitPieces R A x` holds. There is a finite measurable cover of
\(\Omega\) such that on each piece a list of continuous functions on
\(\Omega\) gives exactly one representative in \(A_w\) per orbit meeting
it. A single index in that list represents the orbit of \(x_w\) throughout
the piece. No continuity of the action or of the distinguished point is
required.
