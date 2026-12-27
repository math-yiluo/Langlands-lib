# Proof using the mixed construction

`Langlands.Endoscopy.Classification.mixedLate` proves [`MixedLateStatement`](MixedLate.md).

`LocalSystem.smaller_packets` projects the smaller packet conclusions from the component induction hypotheses. For a proper non-tempered row, `positive_of_properRow` obtains normalized induction from `MixedRow.relations` in the mixed construction, or from `normalizedInductionOfSmaller` for residual input. `of_towerStrings` identifies the general linear representations used in these operators, and `lateSpeh` gives positivity. `component_unitary_of_induction` now supplies unitarity for each occurrence.

`mixedLateSteps` applies `lateInput_of_earlier` first. For a tempered parameter use ECR1 from its relations and `of_padicTests`. For a non-tempered `DistinctGood` parameter, the degree is positive, so the late input applies and its comparison gives `unitary_members`. In the remaining case, use `coProper` if the parameter is co-tempered. Otherwise apply `MixedInput` with the smaller packets, the restricted comparison and the two restrictions of the full relations. This supplies a mixed row, hence the preceding positivity argument applies in both cases.

Finally `mixedLate` uses `MixedInput.allParameters` to obtain the full relations from the two initial ranges before applying either late step. This argument only needs the sources at the given degree. Specializing it to `oddSO 2` gives both conclusions at `mixedPlane` from the degree-four sources.
