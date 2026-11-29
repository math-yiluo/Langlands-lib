# Schematic images of group homomorphisms over a field

A quasi-compact homomorphism of group schemes over a field factors through a
closed subgroup whose underlying scheme is its scheme-theoretic image. The
image is smooth when the source is smooth and the target is locally of finite
type. Over an algebraically closed field the projection under these hypotheses
is faithfully flat and locally of finite presentation.

`SchematicImageOver` supplies the image over the original base and the
schematic dominance of the projection. Over a field both objects are flat, so
`ImageGeneration.isSchemeTheoreticallyDominant_tensorHom` gives schematic
dominance on their products. The homomorphism identities for the original map
then give the restricted multiplication and inverse by closed-immersion
lifting. The unit comes from the source, and the inclusion is a monomorphism,
so `GroupObjectDescent.grpObjOfMono` supplies the group laws. The projection
and inclusion preserve the group operations by construction.

Geometric reducedness of the smooth source descends along the schematically
dominant projection using flat base change. The image is locally of finite
type by its closed immersion into the target. Mathlib's `smooth_of_grpObj`
then makes the image smooth. Flatness of the projection follows from
`DominantHomFlat.flat_of_isDominant`, and over an algebraically closed field
`DominantHom.rational_surjective_of_flat` and `DominantHom.surjective_of_rational`
yield surjectivity. Local finite presentation follows from local finite type
and the locally Noetherian image.

The factorization supplies the image step used in the proof of Lemma 2.4 of
Brian Conrad's *A Modern Proof of Chevalley's Theorem on Algebraic Groups*.
