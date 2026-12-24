# Combining single-place values

The subgroup `graph` records three images of an adelic cocycle. Its
first two coordinates are its families of finite and real local classes,
and its last coordinate is the class of its reduction modulo diagonal
points. Pointwise multiplication and inversion preserve all three
relations, by the definitions of the group operations on locally
constant first cohomology. Projection of a given cocycle to a local
place determines the local cocycle pointwise, hence determines its class.

Assume `AdelicTorusLocalizationStatement` and that $T$ is a torus. If
both families are trivial, the injectivity clause of localization makes
the cocycle a coboundary. Its reduction remains a coboundary, so the
third coordinate is trivial (`graph_trivial`). Taking the quotient of two
triples with the same local families then proves uniqueness of the third
coordinate (`graph_unique`).

In `graph_product` we multiply triples with one prescribed component,
using a finite support for the nonarchimedean family and all real places.
The local coordinates recover exactly the given families. In `assemble`,
uniqueness identifies the resulting third coordinate with that of the
original adelic cocycle. Applying the given isomorphism and evaluating at
the component of a fixed dual character both preserve products. Each
factor is identified by the assumed equivalence with `HasAdelicTorusValue`.
This reduces the comparison to realizing a normalized value for each
single-place family.
