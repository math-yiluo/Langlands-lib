# Reduction of paired motion to a tame pair

`TameNormalizerMotionStatement` is an internal sufficient condition for
`NormalizerPairedMotionStatement`. The latter formulates the normalizer
comparison motivated by Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, Proposition 3.8 and
§§3.9, 5.3 and 6.9. The additional cocharacter condition and the choice
of one pair here arise from the argument using projections in
`FacetMotionDirections`.

Keep the good characteristic and rank bounds, the two fields and both
pairs of charts with common words, compatible transports, inclusions,
maximal apartments and arbitrary rational coordinates. Fix a normalizer in
the smaller chart of the first field. Prescribe a single pair of ambient
positions, both tame on the whole character lattice and with transport-fixed
difference. Assume the normalizer carries this pair in both charts. The
statement asks for a normalizer in the smaller chart of the second field
that matches the split cocharacter action, carries the pair in both charts
and matches leading terms at the pair in both charts at every rational
depth. The statement allows the partner to depend on the prescribed pair.

The reduction assumes this single-pair statement, `FacetExtensionStatement`
and `FacetTameRepresentativeStatement` for the first field. Given any ambient
move, `pairedMotion_of_move` first translates to tame root values using the
normalizer's action on directions in the ambient chart. It then chooses
tame representatives with fixed difference. Extension of motion supplies
the smaller-chart move there. The single-pair statement gives a partner.
The common action on cocharacters passes through the inclusions and yields
matching directions in both pairs of charts. `MatchesMotion.extend` in
each pair makes that same partner work at all required positions.

If there is no ambient move but a smaller-chart move exists, apply this
argument to the identity inclusions of the smaller charts. The requested
ambient implications are vacuous. If neither move exists, the identity
normalizes the maximal split torus furnished by the second apartment and
all four implications are vacuous. The reduction itself does not construct
the partner for a prescribed tame pair.
