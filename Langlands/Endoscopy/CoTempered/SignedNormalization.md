# Signed Levi extensions and the two residual packets

The reduction in AGIKMS, *Local intertwining relations and co-tempered
A-packets*, §6.2, pp. 104–105, uses multiplicativity for the paired
operators and the pairing scalar on the residual factor. This module
states an internal deduction of the corresponding inputs to `PacketStage`
from the signed Levi trace comparison.

`PacketCoordinates.SignedData R p` specifies the unit law for each
unpaired operator, natural translates with their composition law, and
one choice of twists and Levi factors. The lifts must obey `SignedLifts`,
the block twists must be involutive, and `ProductIdentity` must hold at
every Weyl element and residual component. These are hypotheses on the
same presentation and operator system used in the conclusion.

`SignedNormalizationStatement` assumes `PacketInput` and `TemperedInput`
for the local system at the ambient group, the second endoscopic
character relation for its co-tempered parameters, and an assigned Aubert
family through the ambient degree for the chosen extension. It gives
`Normalized` and `ResidualScalars` under `SignedData` in two cases.

* The presented key is co-tempered on the ambient group or a group of
  strictly smaller degree, and its residual parameter is co-tempered.
* The residual parameter is tempered and its degree is at most the
  ambient degree.

In either case `Normalized` includes multiplicativity of the extensions
at every residual support class. `ResidualScalars` identifies their action
at Weyl element one with the pairing of each residual occurrence. This
formulation allows the empty presentation and keeps the top-degree
co-tempered character hypothesis explicit.
