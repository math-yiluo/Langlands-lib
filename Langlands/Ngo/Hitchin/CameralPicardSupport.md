# The same discs for the conductor and the Picard kernel

`CameralPicardSupportStatement` combines the local calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§3.7.5–3.8.3 (pp. 47–49), with the product and sum formulas in §§4.8.2 and 4.9.1–4.9.5 (pp. 68–70). It makes the choices in the passage from the local groups to the global sum explicit.

The base is a proper, smooth, geometrically connected curve over a field of good characteristic for the reduced based root datum. The line bundle and torsor give a twisted cameral cover with a deck splitting and compatible action in line coordinates. We work at a geometric point of the generically regular locus. The map `j` of commutative group schemes on the resulting curve must satisfy `CameralPicardDiscs`. In particular it is an isomorphism over the regular open and admits a normalized comparison with compatible section coordinates on some formal disc at each bad point.

There is a finite set \(S\) of geometric points, exactly the complement of the regular open. For every geometric point \(x\) one can choose a disc and coordinates giving a section arc \(\xi_x\) and an equivariant cameral square. The order \(d_x\) of the full root discriminant is positive precisely on \(S\). The correction \(c_x\) satisfies `IsArcConductor`, which uses the inertia codimension and records the rank drop for realizations of the normalized model.

At \(x\in S\) the same disc and arc identify the map with the local comparison and give a group \(Q_x\) representing its local Picard kernel. Its dimension is the Lie defect \(\delta_x\) of \(\xi_x\). With \(\Delta\) the geometric value of `cameralDelta`, the formulas are

\[
2\delta_x+c_x=d_x,\qquad
\Delta=\sum_{x\in S}\delta_x,\qquad
2\Delta=\sum_{x\in S}(d_x-c_x).
\]

The additive equality is included so that the degree conversion does not rely on truncated subtraction. `LineFrameDegreeStatement` gives \(2\Delta=|\Phi|\deg D-\sum_{x\in S}c_x\) in the integers, with \(\Phi\) the full root set. Independently, `HasPicardDiscProduct` gives a smooth representation of the stack kernel whose group is isomorphic to the product of these very \(Q_x\) and has dimension \(\Delta\). The passage to the affine rank of an unframed Picard group requires further hypotheses.
