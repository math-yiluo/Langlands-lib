# Haar normalization of the projection from a central quotient

Let \(G\) be a second-countable locally compact Hausdorff group with
center \(Z\). Let \(H\) be a closed subgroup containing \(Z\) such that
\(Z\backslash H\) is compact. `CentralQuotientFiniteFiberStatement`
starts with regular two-sided Haar measures on \(G\) and \(H\) and a
compatible measure on \(H\backslash G\). It gives a Haar measure on
the quotient group \(G/Z\) whose pushforward to \(H\backslash G\) is
the supplied compatible measure.

Choose Haar measure on \(Z\) and transport it to the corresponding
subgroup of \(H\). The two Weil formulas construct compatible measures
on \(Z\backslash G\) and \(Z\backslash H\). To see that the first
measure is left Haar on the quotient group, lift each compactly
supported continuous quotient test to a test on \(G\) by subgroup
averaging. Left translation commutes with this averaging because \(Z\)
is central, and the left invariance of the ambient Haar measure now
gives the quotient measure identity. Under the projection to
\(H\backslash G\), the quotient measure scales by the total mass of
\(Z\backslash H\). This mass is positive and finite, so its reciprocal
normalizes the Haar measure as asserted.

The result supplies the measure comparison for an elliptic average
on the full center quotient \(G/Z(G)\) and an orbital measure on
the full stabilizer quotient \(H\backslash G\). This adapts the
comparison in Harish-Chandra's *Admissible invariant distributions
on reductive \(p\)-adic groups*, §1.6, Lemma 1.19, printed pp. 12–13
(PDF pp. 27–28). In the source, \(Z\) is the split component of \(G\)
(§1.4, printed p. 10, PDF p. 25).

`centralQuotientHaar_isMulRightInvariant` concerns a locally compact Hausdorff
second countable topological group with two-sided Haar measure and Borel
structures on the group and its quotient by the center. Every left Haar measure
on this quotient is also right invariant. A compatible quotient measure for the
closed central subgroup is right invariant on the left coset space and is Haar
under the normal quotient homeomorphism. Right translations pass through that
homeomorphism. Haar uniqueness transfers the invariance to the supplied measure.
