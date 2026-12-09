# Tame Hecke transport of point-count coefficient sheaves

The two legs of a tame Hecke correspondence pull the point-count
coefficient system back to the model at the Hecke intersection.
For each leg, `cmHarrisPointCountHeckeLegIso` first compares inverse
image with descent from the pulled-back torsors. It then uses the
equivariant map from the common frame covers to identify that descent
with descent on the common covers. The second comparison restricts
the coefficient actions through the corresponding map of deck groups.

The scaled lattice map intertwines the transporter action and the
forgetting action on the common frames at every congruence level.
`cmHarrisPointCountHeckeCoefficientMap` descends the lattice map to
the common covers and conjugates it by the two leg comparisons.
The map goes from the transporter inverse image to the forgetting
inverse image. Both comparisons and the reduced lattice map are
natural in the congruence index.
