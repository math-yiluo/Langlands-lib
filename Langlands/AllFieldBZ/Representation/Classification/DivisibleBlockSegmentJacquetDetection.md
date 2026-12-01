# Detection by refinement into equal cuspidal blocks

Suppose \(\pi\) embeds in normalized induction from a quasicuspidal
representation on uniform blocks of size \(r\). Given a nonzero
subquotient \(X\) of a normalized Jacquet module of \(\pi\),
`localFieldMinimalRefinedJacquet` supplies a refinement at which \(X\)
has nonzero quasicuspidal Jacquet module. The refined module is pulled
back along `flattenedLeviEquiv`. The surjective
`flattenedJacquetQuotientMap` and the injective refined map on the
subobject give a pullback presentation of the refined module as a
subquotient. Exactness for the ordinary Jacquet map on the embedding
of \(\pi\) puts that presentation inside the flattened Jacquet
module of the original induction.

The theorem `exists_refinement_size_eq` uses the nonassociation
criterion for quasicuspidal subquotients to force association with
the original uniform shape. All blocks of the flattened shape
therefore have size \(r\). The original coarse shape determines
a unique ordered refinement with these sizes.

In `jacquet_map_injective`, apply this argument to the nonzero
target of a surjection from the coarse Jacquet module. A nonzero
kernel would survive the same refinement and inject into the refined
source. By surjectivity of the flattening map, a nonzero refined
kernel vector lifts to a nonzero vector in the uniform-block Jacquet
module of \(\pi\). This vector is killed by the surjection onto the
nonzero refined target. Irreducibility of the uniform-block module
forces that surjection to be injective, which rules out the vector.
