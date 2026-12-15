# The nonstandard coefficient for the identity isogeny

`Langlands.Endoscopy.Nonstandard.coefficientOne` proves `CoefficientOneStatement` directly from the [lattice formula](LatticeCoefficient.md). Let $D$ be a based root datum and $\rho$ a common action of a finite group on the two copies of $D$ over the identity isogeny. Assume the two action homomorphisms agree and the two root subsets of the Levi pair $M$ coincide.

For any root subset $S$, let $R(S)$ be the fixed part of its integral coroot span, embedded in the rational cocharacter space. The pushforward of `Isogeny.refl D` acts by the identity on this space. Thus `AddSubgroup.map_id` removes the transport of the first lattice, and equality of the actions identifies it with the second. The local lemma `diagonal` now computes

$$
  \rho.\mathrm{index}(S,S) = [R(S):R(S)] = \frac{1}{1} = 1.
$$

Indeed, `AddSubgroup.relIndex_self` gives one for each ordinary index in `relativeIndex`, even when $R(S)$ is zero. After rewriting the first Levi subset as the second, `diagonal` applies both to the full root set in the numerator of `CommonAction.coefficient` and to the common Levi subset in the denominator. Their quotient is one.
