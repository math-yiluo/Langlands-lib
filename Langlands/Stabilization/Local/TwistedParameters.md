# From regular matching to transfer with prescribed support

This is a localization of geometric transfer for the support arguments
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.3.9, p. 969 and VIII.4.4(4)–(5), pp. 976–977. The input
[`LeviTransfers`](Weighted/Endoscopic.md) includes the ordinary transfers
and their geometric image assertion from vol. 1, I.5.7–8, pp. 132–138.

Work over a nonarchimedean local field of characteristic zero. Let
$P$ be an orbit parameter on the twisted Levi and $Q_i$ stable parameters
on the auxiliary targets, all with values in one zero-dimensional
Hausdorff space. `MatchingLabels` requires that for each strongly
regular matching row $p$ and every regular source point $x$ in its norm
locus, $P(x)=Q_i(\pi_i(p))$, where $\pi_i$ is the central projection.

`TwistedParametersStatement` asserts that these very parameters give
[`LeviParameters`](TwistedLift.md). In particular the values downstairs
are invariant under rational twisted conjugation, and ordinary transfer
commutes with clopen cutoffs. For every finite label set $S$, a source
distribution is geometric and supported over $S$ if and only if it
is a sum of transfers of stable geometric distributions supported over
$S$ on the corresponding targets. The support condition on the target
uses the pullback of $Q_i^{-1}(S)$ under $\pi_i$. A single label may
include many rational orbits. The result assumes the stated geometric
image equality and gives no uniqueness of the summands.
