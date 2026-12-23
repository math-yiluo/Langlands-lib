# Intrinsic comparisons for the dual torus maps

The finite block representation used in `DualModel.Embeddings` is faithful. This lets us deduce four properties of `pointEmbed` before choosing a new representation.

* Its image is its own centralizer on complex points. The image of a commuting point in the block representation belongs to the matrix centralizer and hence to the matrix torus by `embed_centralizer`. Injectivity then gives membership in the point torus. Commutativity gives the reverse inclusion.
* `pointEmbed_compare` identifies geometric conjugation comparisons with conjugation on complex dual points. In `embed_compare`, every matrix conjugator in the dual subgroup lifts to a point by `theLGroup_dual`. Injectivity reflects the conjugation equations, and applying the representation gives the converse.
* The geometric coroots are exactly the weights defined by `IsPointRoot`. Apply `isDualRoot_iff` to `embed_coroots` using closedness of the block representation.
* `pointAction` is the action on points induced by the pinned automorphisms attached to the star action. For each Galois element, `pointEmbed_galois` gives a point whose conjugation after this action realizes the prescribed torus action. Indeed, the lift in `embed_galois` factors as the matrix of a point times the block shift. Conjugation by the shift realizes the pinned action by `blockShift_conj`. Cancel the faithful representation to obtain the equation on points.
