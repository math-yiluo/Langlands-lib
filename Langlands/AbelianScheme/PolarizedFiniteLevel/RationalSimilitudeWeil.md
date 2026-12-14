# Complex absolute values of rational polarized similitudes

`DualWitness.rosatiData` uses the chosen dual scheme, its geometry and its inverse Poincaré bundle to supply the witnesses for the Rosati construction.

Let $A$ be an abelian variety over an algebraically closed field, with a rational dual-valued map for which some positive integral multiple is a polarization. Suppose a rational endomorphism $\pi$ is integral over $\mathbb Q$ and pulls this map back to $q$ times itself. The theorem `DualWitness.normSq_eq_of_rationalPullback` proves that every complex root of the rational minimal polynomial of $\pi$ has squared absolute value $q$.

`DualWitness.double_amplePresentation` obtains a presentation of twice the integral polarization by the diagonal pullback of the Poincaré bundle. The field-presentation theorem gives ampleness after base change by the identity. Pullback by the inverse of the projection then gives ampleness on $A$ itself. The diagonal Mumford identity identifies the resulting map with the double.

The pullback equation persists under this scaling. The Rosati adjoint for the double therefore satisfies $\pi^\dagger\pi=q$. The proof uses `RosatiTrace.trace_involution_mul_self_pos` on the ample presentation and applies `PositiveFormSimilitude.normSq_eq_of_involution_mul_self` with the rational Tate trace at an invertible prime. This extends the positivity argument used in `FrobeniusWeilProof` to the given rational endomorphism.
