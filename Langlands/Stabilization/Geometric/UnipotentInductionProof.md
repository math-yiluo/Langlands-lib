# Detecting the identity part under Levi induction

`Langlands.Stabilization.Geometric.unipotentInduction` proves
`UnipotentInductionStatement`. The comparison
concerns the identity class modulo the prescribed central torus. It uses
semisimple matching as a hypothesis on the projected induction maps.

At a single place, `LeviEmbedding.RespectsCenter.mem_range_iff` compares
membership in the images of the two tori. Transport a torus point through
the isomorphism and use `GeometricallyConjugate.eq_embed_iff` to recognize
its image in the other component. For the converse, pull the point back
through the inverse isomorphism. The Levi embedding is a composite of
closed subgroup embeddings, so equality after applying it implies equality
in the Levi.

`GlobalCentralTorus.Character.existsUnique_unipotentPart` starts with the
tuple of identities in a component over the specified places. Each identity
is unipotent and thus has semisimple part one. A central
translation stabilizing its conjugacy class is trivial by injectivity of
`embedAt`, so the central character condition holds. The stable part of
this class supplies the desired part. Uniqueness follows from uniqueness
for parts containing an identity class.

For `LeviInduction.MatchesParts.unipotent_iff`, choose the representatives
in the matching condition. Being in an identity class amounts to lying in
the image of `embedAt`. This can be checked one place at a time since local
preimages assemble into a tuple. Apply the single-place result using the
compatibility of the embeddings with the central tori and the equality of
the two place sets.

Finally, whenever an induction projection is nonzero, semisimple support
gives matching parts. Thus its input belongs to the unipotent basis if and
only if the output part is unipotent. Choose identity parts at the enlarged
set of places and apply `unipotentProductSupport` to the full group and
each proper Levi using the ellipticity assumptions. These product results
and the reverse implication construct `IdentityParts`. The forward
implication and uniqueness force each projection of a unipotent input
onto any other part to vanish.
