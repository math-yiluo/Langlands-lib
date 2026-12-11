# Comparison on the Eisenstein convergence chamber

For the rank-two series in §II.3 of Kazhdan and Patterson's *Metaplectic forms*,
write \(s=\nu_0-\nu_1\) for the root coordinate and \(\sigma\) for the real
exponent of the Gauss character. The gap between the real parts of the
inducing exponents is \(\sigma+\operatorname{Re}s-1\).
The Eisenstein convergence condition that this gap exceed one gives
\(\sigma+\operatorname{Re}s>2\), the region defined by
`kpRankTwoGaussEisensteinChamber`. The normalized Gauss series is holomorphic
on the larger half-plane \(\sigma+\operatorname{Re}s>3/2\).

The proof propagates equality with a holomorphic function across a connected
open region. At a closure point of the locus of local agreement, a ball
inside a meromorphic presentation supports the holomorphic difference of
the numerator and the denominator times the comparison function.
Density of the meromorphic function's holomorphy domain and continuity
extend its vanishing to an open patch. The holomorphic identity principle
then gives vanishing on the ball. A second application of that principle
to the denominator rules out an open patch of disagreement.

The Gauss convergence region in the two parameters is convex because it is
the inverse image of a half-plane by the root coordinate.
`exists_kpGaussNormLineContinuation_of_strong_chamber` applies the comparison
argument there, then uses
`exists_kpGaussNormLineContinuation_of_comparison` to obtain the one-variable
continuation and its pole bounds under the stated local hypotheses.

[Kazhdan and Patterson, *Metaplectic forms*, §II.2–3](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
