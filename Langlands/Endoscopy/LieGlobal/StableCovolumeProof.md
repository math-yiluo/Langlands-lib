# Transporting the two quotient measures for a regular orbital integral

`stableCovolume` uses `adelicTransport_of_regular` to obtain a single topological group isomorphism \(E:C_X\to C_Y\) preserving membership in the principal subgroup. The choice of \(E\) precedes the choice of measures.

`transportOrbitalMeasures` proves the measure comparison for any such \(E\). Surjectivity and the membership equivalence give \(E(D_X)=D_Y\), hence a homeomorphism of the rational left quotients. Push the stabilizer measure and the rational quotient measure forward along these two maps. `QuotientIntegration.isCompatible_map_count` gives their compatibility with counting measure. The preimage of the entire rational quotient is the entire source, so their quotient masses agree even when infinite.

The transported stabilizer measure is right invariant, positive on nonempty open sets and finite on compact sets. Commutativity of the target torus gives left invariance. Closedness of the stabilizer and right invariance of the ambient Haar measure allow `QuotientIntegration.compatibleMeasureExists` to supply the orbital quotient measure. This completes the system with the required stabilizer measure and covolume.
