# Character densities on archimedean covers

`kpArchCharacterDensity` proves `KPArchCharacterDensityStatement`.
The result concerns the trace of each individual irreducible unitary representation admissible at the indicated compact subgroup, for the specified Haar measure.

The archimedean coordinates identify the group with all units of its real matrix algebra. The hull is the full unit group. To check `IsConnectedRealPoints`, the proof follows the analytic argument of `glRealConnectedRealPoints`. The identity component of the hull contains an open neighborhood of the identity in the algebra. A real polynomial vanishing there vanishes everywhere by analytic uniqueness. The theorem `connectedRealPointsInnerType` now gives inner type. This argument allows disconnected groups in the ordinary topology.

The preimage of the Cartan maximal compact is compact by properness of the finite covering. The image of any compact overgroup is compact and contains the whole Cartan maximal compact by surjectivity. Maximality downstairs forces equality of the images, so the overgroup lies in the original preimage.

In the lifted exponential atlas, `kpCoverHarishChandra` and `harishChandraRegularCharacter` give a character function, integrability after multiplication by every smooth compactly supported test, and the trace formula. Taking complexifications of real bumps gives local integrability by `locallyIntegrable_of_integrable_bump_mul`.

The composite of the projection with the matrix embedding is continuous and injective near the identity. Applying `kpArchMatrixChart` in the two atlases makes the identity map smooth from the lifted atlas to the given one. Each test in the given atlas therefore defines a test in the lifted atlas with the same values and compact support. The integrated operators agree on every vector, which transports both trace class and the integral formula.
