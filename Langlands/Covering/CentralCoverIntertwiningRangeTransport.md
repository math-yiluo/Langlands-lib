# Transport of covering intertwining integrals by parabolic range

`coverIntertwiningIntegralRangeTransport` identifies the raw intertwining
integrals in two presentations with equal source and target radical
images. It assumes that the two target radical lifts agree over the same
adelic points and that the two twists of the section agree.

The proof writes both integrals using the common represented subgroups.
Their rational stabilizers, quotient representatives and normalized Haar
measures then agree, and the lift and twist hypotheses identify the
integrands. `coverParameterTwist_restrict_of_comp_eq` gives the required
twist identity for an inclusion-compatible parameter restriction. The
series identity `coverEisensteinSeries_restrict_range` uses this same twist
identity and equality of the rational parabolic coset spaces.

This change of presentation is used in the covering comparison for
Bernstein and Lapid, *On the meromorphic continuation of Eisenstein
series*, Theorem 2.3(4). [Journal article](https://doi.org/10.1090/jams/1020)
