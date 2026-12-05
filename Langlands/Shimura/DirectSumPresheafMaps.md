# Morphisms out of direct sums of module-valued presheaves

For any family of functors \(F_i\) to complex vector spaces,
`directSumPresheaf F` forms the direct sum pointwise.
`directSumPresheafIso` assembles a family of natural isomorphisms
\(F_i\cong G_i\) into an isomorphism of their direct sums.
`directSumPresheafDesc` assembles a family of natural transformations
\(F_i\to H\) into a single natural transformation \(\bigoplus_i F_i\to H\).

These are consequences of the universal property of the module direct sum.
At each object the constructions use `DirectSum.congrLinearEquiv` and
`DirectSum.toModule`, respectively. To prove naturality, Lean checks the
square after precomposing with each summand inclusion `DirectSum.lof`.
Each such equality is the naturality of the corresponding summand map,
using the pointwise transition maps of `directSumPresheaf`.
