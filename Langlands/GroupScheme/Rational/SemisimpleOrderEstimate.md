# A uniform order estimate over finite fields

`Langlands.GroupScheme.SemisimpleOrderEstimateStatement` asks for a positive
real constant \(C_d\) for each natural number \(d\). For every finite field
\(k\) of order \(q\) and every semisimple group \(G/k\) of Lie dimension
\(d\), the requested inequality is

\[
\left|\frac{\#G(k)}{q^d}-1\right|\leq \frac{C_d}{q^2}.
\]

The points are the rational points of the group scheme. The explicit
affineness instance allows `Lie.dimension` to use the dual-number Lie
kernel. The hypotheses include nonsplit groups and allow arbitrary finite
scheme-theoretic centre, with no condition on the fundamental group.

This internal statement isolates the counting problem in the
[semisimple gauge estimate](../../Stabilization/TwistedElliptic/TamagawaTraceTests.md).
For a smooth integral model the [congruence index formula](../IntegralModel/CongruenceIndex.md)
gives the order of the special fibre's group of points as the index at
level one. When a congruence class has mass \(q^{-d}\), the total mass is
therefore the normalized order in the display. Uniformity in the group
and the field makes the same constant applicable as the special fibre
varies. This file states the finite-field estimate independently of
integral models or measures.
