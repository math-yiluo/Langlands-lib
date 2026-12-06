# Simultaneous descent of finitely many model morphisms

`exists_modelMorphisms` descends a finite family of scheme morphisms over the
limit of a cofiltered diagram of affine bases. Each source model is
quasi-compact and quasi-separated over the original base, and each target
model is locally of finite presentation. The resulting morphisms lie over
one base in the diagram and satisfy the comparison squares with the prescribed
limit-fibre morphisms.

The proof applies `exists_modelMorphism` to each morphism. Cofilteredness then
gives an object mapping to the finitely many resulting stages. The pullback
universal property transports each morphism to that object. The first
projection of its comparison square follows from the original square and
the cone identity. The second projection follows from the fact that both
morphisms are over their respective bases.

`exists_numberFieldLevelModelMorphisms` applies this result to finite-type
models over the ring of $S$-integers in a number field. The colimit of the
rings of $T$-integers for finite $T \supseteq S$ is the number field, by
`numberFieldSIntegersOverIsColimit`. The generic-fibre comparison is expressed
using `numberFieldModelGenericFiberBaseChangeIso` and follows from
`modelConeLeg_naturality`. For a span, the family can be indexed by the two
arrows, with their common source and the two target models.
