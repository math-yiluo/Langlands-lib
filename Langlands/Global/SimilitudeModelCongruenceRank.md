# Lie rank from deep congruence masses

For a smooth affine integral model over a Henselian local domain,
`IntegralModel.smoothLieBasis` gives a basis of its Lie module indexed by its
rank. The construction uses finite projectivity of the Lie module of a smooth
affine group scheme and freeness of flat modules over a local ring.

Suppose the maximal ideal is nonzero and principal and the residue field has
order \(q\). Under an injective homomorphism of generic points into a group with
a left-invariant measure, suppose the images of the congruence subgroups are
measurable and have mass \(q^{-d(n+1)}\) at level \(n+1\) for all sufficiently
large \(n\). The congruence tower computes the relative index of two successive
levels as \(q^e\), where \(e\) is the Lie rank. Left invariance expresses the
shallower mass as that index times the deeper mass. Taking real values and
cancelling the positive deeper mass gives \(q^e=q^d\), so \(e=d\).

`measure_integralPoints_of_eventually_measure_congruenceSubgroupAt` uses this
rank identity in the integral point mass formula of
`SimilitudeModelResidueMass`. If the image of the integral points is measurable
and the special fibre has finitely many rational points, its mass is the
number of those points divided by \(q^d\).
