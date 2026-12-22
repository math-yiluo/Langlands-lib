# Gluing the regular values over the imaginary axis

This module combines the fiberwise extensions for the same-Levi
normalization of AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151.
Let \(\pi:E\to\mathbb C\) be a continuous complex linear functional
with \(\pi(v)=1\). A family \(U\) `Regularizes` \(W\) if it equals
\(W\) wherever \(\operatorname{Re}\pi(t)\ne0\) and satisfies `UnitaryAt`
at every other point. That condition includes analyticity of all
fixed-picture scalar tests and continuity and preservation of the
Hilbert norm on smooth sections at the given point.

At \(t\) with imaginary coordinate, the points \(t+rv\), for nonzero
real \(r\) tending to zero, approach \(t\) from the region of agreement.
Taking limits of scalar tests and using separation by the Hilbert dual
and injectivity of the embedding proves uniqueness. It also proves
agreement with the original family at points where its scalar tests in
the pictures at \(t\) are continuous. `Regularizes.eq_scaled` applies
this criterion to a continuous scalar times a tested family.

`glue` selects the local extension indexed by \(\pi(t)\) on every
imaginary fiber and leaves the given family unchanged elsewhere.
For each test, the extension at one coordinate has continuous test
values throughout some neighborhood of the point by analyticity.
At any nearby imaginary fiber the chosen extension there agrees in
that test by the same transverse limit. Hence the glued test agrees
locally with the original analytic test. The neighborhood may depend
on the test.

`regularize_arthur` applies this to the two directions of
`Plancherel.extend` with continuous parameter maps, unitary inducing
data, pole bounds and unnormalized adjointness at imaginary coordinates,
and the unnormalized density identity and agreement of pictures on
punctured neighborhoods of every coordinate. The resulting pair is
mutually inverse on the imaginary fibers. Both inverse identities also
hold above a punctured neighborhood of each complex coordinate by
transporting the transverse identity in pictures and using the
fiberwise inverses at imaginary coordinates.
