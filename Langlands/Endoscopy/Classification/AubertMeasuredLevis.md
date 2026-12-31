# Ordered Levi tests from measured coordinates

`Orbital.LeviRows` specifies the geometry of an ordered Levi matching
problem. It uses the measured coset and product coordinates of
`PacketMatching`, the central and torus measures, class correspondences
and the source and target orbit identifications of `AubertProductOrbits`.
It also requires `LocalMatching.LocalSolutions`, the local existence of
matches around each point of a common parameter space as in `SingleTransfer`.

`OrderedCuts.leviCharts_of_measured` constructs the `LeviCharts` input of
`OrderedMatching` when such data are supplied for every parabolic and Weyl
index. On the source side one pulls back a full test along the coset map.
The orbit identification and trivial twisting character give the source
test identity, in particular on supported tests.

On the target side an arbitrary auxiliary test must be represented on the
product of the full Levi groups. `Datum.compact` first uses triviality of
the auxiliary projection to turn compact support modulo the center into
compact support. `Ordered.exists_pair` transports the resulting
Schwartz–Bruhat test to the pair of connected subgroups. The proof of
`extend_pair` writes this test as a finite sum of pure tensors and extends
each factor by zero across its open subgroup. Evaluation on the subgroup
recovers the given test. The product orbit identification now yields the
target integrand comparison. This proof places no pure tensor restriction
on the auxiliary test.
