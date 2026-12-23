# Compatibility on the tempered and co-tempered intersection

The assignment in AGIKMS §5.4, Theorem 5.4.1, uses a duality map on
the labels and a correction character on the pairing. For a parameter
that is also tempered the table already has a packet.
`AubertFamily.overlap_of_tests` identifies these two prescriptions up to
a bijection preserving labels and pairings, under the conditions below.
This is an internal application of the two transfer formulas.

* `TemperedThrough` asks for ECR1, ECR2 and multiplicity freedom on
  tempered keys through the given standard degree. `LocalSystem.temperedThrough`
  extracts these data from `TemperedInput`. The table must also present
  its parameters.
* `ComparisonAt` collects the sign and virtual character calculations,
  the principal transfer with its normalization and the ordered transfer
  with closure under both twisted factors. These data are needed at
  keys in the intersection.
* `OverlapTest` requires the prescribed support, an ordered match, and
  principal preimages of the two connected tests in the coordinates of
  the chosen factor keys. `OverlapTests` asks that these tests span the
  supported character evaluations and that the component and determinant
  conditions of `LocalPacketRecovery` hold on the intersection.

For such a test `distribution_overlap` first uses the tempered ECR2.
Both twisted factors are tempered because the twists preserve Arthur
dimensions. Closure gives co-temperedness and the degree bounds. On each
factor the tempered ECR1 at a principal preimage and the normalized
virtual transfer give the factor sign times its virtual sum. The
product of signs is the correction character times the whole parameter
sign. The ordered virtual formula now gives exactly the distribution of
the constructed packet. There is no strict descent requirement, so this
calculation includes the zero class.

The swapped source is tempered, and the duality map is injective.
Consequently `AubertRow.packet_free` gives multiplicity freedom for the
constructed packet. `localIndependence` supplies the linear independence
of the actual irreducible character evaluations. Applying
`ECR.Spectrum.matches_of_spanning` proves `Overlap` without first
assuming that either packet has been assigned to the other.
