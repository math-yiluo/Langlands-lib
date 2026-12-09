# The single-place component of a scaled tame transporter

`cmHarrisTameLambdaComponent` evaluates the product splitting of the full
Harris lattice at the chosen coefficient place. A vector at that place lifts
by taking zero in the other components.

For an arrow induced by a tame transporter, `cmHarrisTameLambdaComponent_transport`
computes its scaled lattice map in the chosen component. Equivariance of the
Harris splitting gives the adelic action on that component, and
`cmHarrisPlaceAction_awayHom` identifies it with the point-count convention
`tameLambdaAction`. The first leg of the normal refinement uses the lattice
inclusion, which leaves each underlying component vector unchanged. The
weighted composite therefore contributes the product of the reverse weight
and the transporter scalar. Taking reverse weight one and lifting an
arbitrary component vector proves that an admissible full transporter
exponent also preserves the single-place lattice at the base level.
