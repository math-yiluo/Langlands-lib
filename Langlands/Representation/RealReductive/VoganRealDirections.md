# Normalized coefficients and the kernel character

This module specializes `SplitPairInduction.derived_pull_iff` to the real
parabolic split extension. Let $i$ be a geometric map of pairs to the zero
Levi pair, with the source tangent curves based at the identity. Form the
pullback along the parabolic projection. Suppose a module on that pullback
has scalar action on the kernel given by the restriction of the normalized
shift. Then `derived_coefficient_iff` identifies two conditions in each degree.

* The normalized parabolic coefficient of $W$ realizes the derived right
  adjoint value on the given module along the pullback map.
* The zero Levi module $W$ realizes the derived right adjoint value along $i$
  on the restriction of that module to the section.

The adjoint module of the parabolic has finite compact orbits in the sense of
finite dimensional spans. Continuity and the derivative identity follow by
extending linear forms to the ambient Lie algebra and using the ambient
adjoint action. Its stable kernel submodule `kernelAdjoint` supplies the
directions. The shift is invariant and annihilates brackets, giving the
scalar direction data `kernelDirections`. The coefficient action formula
of `VoganRealProjection` now gives the prescribed kernel character and the
identity intertwiner on the section. Applying the split extension comparison
and transporting the output along this intertwiner proves the equivalence.
