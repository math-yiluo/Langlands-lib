# Applying the late comparison to every occurrence

This proves `LateStagesStatement` under its stated source hypotheses. `lateInput_of_earlier` takes the fibre for a given parameter from `EarlierInput`, keeps its discrete expansion and applies `LateComparisonProof` with the second endoscopic character relation from `AllParameters`.

For `unitary_of_lateInput`, first separate the tempered parameters. The two earlier steps recover the tempered member predicate, and the general tempered implication gives the forms. A non-tempered parameter has positive degree, since in degree zero all the matrices representing the Arthur action agree with the identity. In the `DistinctGood` case, apply the discrete expansion part of `LateComparisonProof` to the extracted identity.

In the remaining case `unitary_of_positiveInduction` uses the proper Levi's strict descent to recover the forms on the residual packet. The tensor and normalized induction result of `InducedUnitarityProof` gives a positive form on every required induction. For an arbitrary occurrence of the target packet, invert the equivalence in `Assigned`. Its preimage specifies both the residual occurrence and the marked summand. The splitting supplies an intertwining inclusion with a left inverse. Pulling the form back along this injection proves unitarizability of the corresponding label. Repeated labels do not need to be identified, and a quotient without the splitting would not provide this argument.

Finally apply the fixed-degree result at the degree of each index over `localWeilGroup`. The two exclusions for the mixed parameter are the lemmas of `MixedPlane`. Applying the late step and then the unitarity step at `oddSO 2` gives the assertion for the given parameter, without using the final comparison there.
