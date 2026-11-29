# Constant terms of normalized outer Levi restrictions

Fix standard parabolics \(P_I\subseteq P_Q\), and write \(L\)
for the intrinsic standard index in \(M_Q\) corresponding to
\(I\). Take a continuous function invariant under the ambient
adelic radical of \(P_Q\) and under the rational radical of
\(P_I\). Its constant term along \(P_I\) is the average over
the intrinsic radical for \(L\) embedded into the ambient group.

`intrinsicRadicalConstantTerm` proves this using the split
extension of the ambient inner radical. The radical measures
have quotient volume one. A product fundamental domain and the
product Haar formula express the integral over the inner radical
as successive averages. Invariance under the outer radical
makes the first average equal to evaluation. The isomorphism
from the intrinsic radical to the complementary factor
identifies their principal subgroups and normalized Haar
measures. Left rational invariance allows the corresponding
change of quotient representatives.

`normalizedLeviConstantTerm` applies the average to the
normalized Levi restriction translated by a positive split
point and a right compact point. The positive split point
commutes with the intrinsic radical. The intrinsic unipotent
points have norm one, so left multiplication by them leaves the
normalizing parabolic character unchanged. Pull this scalar out
of the intrinsic integral and use the ambient constant term
formula. This gives commutation of the ordinary constant term
with normalized restriction for these inputs.

The source is P. Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, journal p. 14, §3.3,
(3.5)–(3.6), as used in the successive Levi calculation on p. 29.
