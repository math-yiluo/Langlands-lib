# Uniform orbit scales for the Hermitian frame

Assume the simple rational algebra is a division algebra, the involution
is of the second kind and the first coefficient $a$ is a unit. Fix a
normalized frame family and a Haar measure on the ambient adelic group.
`IsNormalizedFrameFamily.uniformScale` produces a single positive finite
factor for all measurable orbit rectangles at a rational level. The
stabilizer may be parametrized by a continuous injective homomorphism
onto it, with a nonzero right invariant measure finite on compact sets.
The parameter group is locally compact and σ-compact with measurable
multiplication and measurable open sets.

The argument applies `exists_uniformOrbitScale`. Finite stabilizer
covolumes give right invariance of ambient Haar by `frame_rightInvariant`.
The normalized family gives an invariant fiber measure, finite on compact
sets, nonzero and concentrated on the orbit. The coset and fiber formulas
for `unitaryFrameProjection` transport along the parametrization.

* At zero, `null_uniformScale` uses the triangular measure from Haar on
  the line group and additive Haar on the shift and skew coordinates,
  assuming s-finiteness of the skew measure. Its nonvanishing comes from
  the product measure. The adelic chart is continuous by the two local
  homeomorphisms, so compact sets have compact image and finite measure.
  `adelicFrameNullMeasure_invariant` supplies right invariance.
* At $a$, `plane_uniformScale` uses `framePlaneInclusion` from the
  stabilizer of the first vector for a fixed unit coefficient $t$. A finite
  rational domain mass for the chosen Haar measure gives right invariance
  by `HasFiniteDomainMass.rightInvariant`.
