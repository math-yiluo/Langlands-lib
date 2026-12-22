# Forgetting a frame at a regular mark

In the setting of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.9 and 5.6, the defect concerns the Picard stack. A choice of
trivialization at a mark gives a different group of classes.
`FramingProjectionStatement` isolates the geometry needed to compare
their ranks. It concerns smooth group models over a geometric field
\(\Omega\), with the parameter and mark defined on the base change
of the curve to that field.

Let \(J\) be the specialization of the smooth affine commutative group
\(J_0\) at the parameter. Assume a homomorphism \(J\to K\) becomes
an isomorphism at the mark and that families of sections of \(K\) are
fppf locally pulled back from ground-field sections. In the cameral
application the mark lies in the regular semisimple open where the
comparison with the normalized group is invertible.

For given unframed and rigidified representations, the conclusion
`HasFramingProjection` asks for a homomorphism forgetting the frame
on every test, with the underlying bundles compared by `onFramedTest`.
It must be affine and smooth of some fixed relative dimension, and its
kernel must receive an étale homomorphism from the group at the mark.
The local constancy hypothesis controls the uncertainty in the frame
arising from global automorphisms of the trivial bundle. The models are
inputs. No dimension formula is assumed.
