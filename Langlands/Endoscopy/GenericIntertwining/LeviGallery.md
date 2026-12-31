# The joint comparison from the geometry of root Levis

This is a conditional form of the nonarchimedean comparison of AGIKMS v3, §1.7, Theorem 1.8.1 and §§2.1–2.3. It uses the same-Levi normalization of Appendix A.6 and Arthur (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.

`CentralExtensions` requires extension of the two-term integral height characters central in the unique separating Levi of each ordered adjacent pair. `LeviGeometry` adds split centrality of the block characters, the condition on compact subsets of each radical and the matrix generation and centralizer conditions of `SplitLevis` on root Levis. These conditions concern the group, the frame and the height homomorphism. They are independent of the inducing representation and the chosen line.

`transverse_of_levi` identifies the singleton separating set by its cardinality. `SplitLevis.coordinate` yields a positive weight whose kernel is central in the separating Levi. Its value on the chosen direction is nonzero by regularity in the unramified gallery. Normalizing by this value gives a coordinate restricting to the identity on the line. `ExtendsCentral.radicalHeight` proves the condition on the integration radical. `CentralCoordinate.preserves` gives the exponent identities from the weight partition.

`joint_of_levi` now gives existence of the joint normalized value for a finite chamber set. `levi_ordinary` and `levi_exceptional` give the two equations by comparison on the line and evaluation on the matched test windows. The measured unramified gallery, signed transport, enumeration of inversions, standardness and the endpoint checks remain hypotheses. The exceptional equation uses the residual lift and its transported target functional.
