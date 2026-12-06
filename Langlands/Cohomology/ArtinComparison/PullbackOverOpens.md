# Restriction and pullback of modules on open subsets

An open in the slice over `U` consists of an open together with its inclusion in `U`. Inverse image under a continuous map acts on these slices. When forming a common refinement in a comma category for this functor, inverse image preserves the intersection of two opens. Cover preservation follows from cover preservation for inverse image on the original spaces.

Intersection with `U` defines a functor from the ambient opens to that slice. It is right adjoint to forgetting the inclusion in `U` because an open in `U` lies in an ambient open `V` exactly when it lies in `V ∩ U`.

The structure morphism `φ` of a map of ringed sites restricts to the slices by evaluating its components on the underlying opens. `overIntersectionAdjunction` is the module adjunction induced by the adjunction on opens, with scalar restriction along `V ∩ U ↪ V` on the right. To compare the two composite direct images, identify the inverse image of `V ∩ U` with the intersection of the inverse images. Naturality of `φ` identifies the two actions of the ambient scalar sheaf. The resulting isomorphism of right adjoints induces `pullbackOverOpensIso` on the left adjoints.

The lemma `pullbackOverOpens_homEquiv` uses the adjunction units to identify the transpose of a restricted morphism under this isomorphism. Evaluating the equality on an ambient open amounts to naturality of the original transpose along `V ∩ U ↪ V`.
