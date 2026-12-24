# Continuity of transfer on real K-spaces

This argument combines `KMatching` and `ArchContinuousTransfer` for the
real K-spaces, transfer equations and test topologies of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, I.2.3–8
and I.5.2. It concerns one fixed endoscopic datum in fixed measures.

For any finite family of source orbital quotients with a single target,
`ArchOrbital.Family.commonMatching` restricts one component's matching
equations to the common rows. If a linear map solves the summed equations,
its composite with extension by zero solves the restricted equations. This
follows by putting a test in just one component in the row sum. Assuming
test stages, the final topology property in each component for the target,
and determination by the common rows, `Family.continuous_transfer` applies
the Fréchet stage argument separately to these composites. The original
map is the finite sum of the resulting continuous maps after projection.

For a real K-space, the source component data and stable target data include
convergence of the orbital integrals. Local compactness of the groups of
rational points implies finite dimensionality of their manifold models.
Thus the stage hypotheses hold, and `KOrbital.continuous_transfer` gives
continuity for every transfer satisfying determining common rows.

`unique_continuous_transfer` and `continuousTransferOfRaw` further assume
componentwise raw matching existence and equality of the discriminant roots,
continuity of the stable orbital functions in the regular variable, and
density of the common regular set. The resulting unique continuous linear
map is `sumTests` for any family of component transfers, by uniqueness.
`continuousTransferOfRaw_inject` shows that its restriction to one component
solves all that component's equations. A full component match exists by the
raw hypothesis. Its class agrees with the restriction on the common rows,
so determination identifies the two classes.
