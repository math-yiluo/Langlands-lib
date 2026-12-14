# Pointwise matching and recovery of central averages on regular powers

This is a local form of the matching in Flicker and Kazhdan, *Metaplectic correspondence* (1986), §8. The construction adapts the proof of `kpStarPullbackMatching` to retain the equality of integrands needed when comparing products on a rational orbit. The recovery assertion follows from the support condition on the covered tests.

For a linear function $f$ and a covered function $u$, `IsKPPowerMatch` requires $f(x)=0$ whenever $x^n$ fails to be regular semisimple, and otherwise requires

$$
\Delta(x) f(x) = \Delta(x^n) u(x^*).
$$

Here $x^*$ is the twisted star map. In `exists_kpPowerMatch` both functions in this equation are central averages. Given Haar measure on the linear centre, one Haar measure on the full covering centre works for all the tests and compatible characters in the theorem. The unaveraged covered test is supported over actual regular powers. Its linear partner is the discriminant-weighted star pullback with the coefficient sum.

The proof uses `kpRegularStarContinuity` for the Schwartz–Bruhat property. A singular power stays singular after scalar multiplication, so every term in the linear average there vanishes. At a regular power the support forces any contributing central multiplier to have determinant an $n$th power. The torus formula and the radical of the Hilbert pairing put that multiplier in the range of `coefficientScalarPower`. Applying `kpCoefficientScalarMeasure` reduces the integral to the coefficient sum and an integral over linear scalars. Scalar covariance of the star map and compatibility of the characters give the equality.

`IsKPPowerMatch.eq_iff` compares two such pairs with the same covering central character and right-invariant central measure. Equality of the linear functions is equivalent to equality of the covered averages. Indeed, each point where either average is nonzero has a central translate over a regular power. That translate differs from a star image by a coefficient. Central covariance therefore extends equality from star images to the whole cover. For the reverse implication the Weyl factor at the root is nonzero on the regular power locus, and both linear functions vanish elsewhere.
