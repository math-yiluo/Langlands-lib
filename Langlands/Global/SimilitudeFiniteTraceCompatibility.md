# Trace compatibility from finite adelic transport

An algebra equivalence over the rational finite adeles intertwining
two involutions induces a continuous isomorphism of their finite
adelic similitude groups. The maps on underlying units are continuous
in the module topology, and the multiplier is preserved.

The principal congruence sets are closed. Each of the two conditions
on the underlying unit and its inverse is the preimage of a closed
lattice completion under a continuous map. Thus the pushforward of a
measure on the first group to the second gives its congruence set the
volume of the transported congruence set in the first group.

`AreTraceCompatible.of_finiteAdelic_transport` compares two product
Haar measures with common trace density on their real slices.
The finite measure on the second group is the pushforward from
the first group. Start with a stable order \(\Lambda\) for the first
group and transport the completion used by the second group back
to the first group. Denote the rational intersection of the result
by \(\Lambda_b\). At every positive level the second group's
congruence volume and absolute trace Gram determinant for \(\Lambda\)
agree with the first group's quantities for \(\Lambda_b\).
The hypothesis `SimilitudeCongruenceVolumeOrderIndependenceStatement`
equates the products of squared finite volumes and absolute trace Gram
determinants for \(\Lambda_b\) and \(\Lambda\) on the first group at
sufficiently divisible positive levels. This supplies the finite
condition of `AreTraceCompatible` for the hermitian-twist covolume
comparison. This normalization is derived for the application of
Kottwitz (1992), §4, Lemma 4.1, and its use of Kottwitz (1986),
(9.6.1)–(9.6.5).
