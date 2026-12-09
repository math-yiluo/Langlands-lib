# Clearing the weights on the projected tame Hecke module

`cmHarrisTameLambdaStageTransport` is the lattice map of a scaled tame transporter
reduced at a power of the maximal ideal at the chosen coefficient place.
`cmHarrisNormalLefschetzTorsionCoefficient_project_clearScalars` compares this map
with the projected coefficient of the generic normal correspondence. If the
weights are \(a\) for the tame transporter and \(m^e m^{t-s}\) for the normal
coefficient, multiplying each composite by the other weight gives the same map.

The proof checks tensors with scalar coordinate one. On full torsion,
`cmHarrisTameLambdaReduction_weightedTransport` identifies the reduction of the
weighted lattice composite with the single-place map at scale \(m^{t-s}\),
multiplied by \(m^e\). On the single-place lattice, clearing the two transporter
scalars gives the same map because both are natural multiples of the same
representation action. Reducing the lattice equality gives the equality on
the quotient modules.
