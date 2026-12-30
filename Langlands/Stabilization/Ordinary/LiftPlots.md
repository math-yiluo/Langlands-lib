# Smooth pullback along joint archimedean plots

`LiftPlots` connects the plot condition in `Endoscopy.Global.JointTests` with
`GeometricTests.SmoothOnDomain` in `Geometric.HeckeTests`. The intermediate
condition `Lift.Regular` on a map from a real manifold to a group asks for
continuity and smoothness after applying any continuous homomorphism to the
units of a finite-dimensional normed real algebra and forgetting the unit
structure. The target group itself needs no chosen atlas.

Constants satisfy this condition. It is preserved by continuous homomorphisms
and pointwise multiplication, since multiplication in the test algebra is
smooth. In a finite product one can therefore assemble a regular family from
its coordinates by successively inserting each coordinate with identities
elsewhere. This argument uses a common parameter manifold for all places.

For `regular_joint`, work first at one infinite place. As in
`Ordinary.Local.LocalTestRegularityProof`, a real-linear left inverse of the
completion embedding into the complex numbers recovers smoothness in the
completion from smoothness of the complex coordinates. The affine point
manifold criterion then gives a smooth map to the Lie group of affine points.
The homeomorphism with rational points transports continuous representations
to that group. `LinearLieGroup.finiteDimensionalUnitHomSmooth` makes them
smooth, so composing and assembling the coordinates proves regularity.

`Regular.height` tests each real height coordinate by exponentiating it to a
homomorphism into the real units and composing with logarithm on its positive
image. For `smooth_pull`, an archimedean entry is obtained by a projection,
a fixed left translation, a matrix representation over the complex numbers,
and a real-linear matrix entry. Its pullback is smooth. Around each parameter
value, continuity lets us use the local expression of the geometric test as
a smooth function of finitely many such entries. This proves smoothness of
the whole pullback.
