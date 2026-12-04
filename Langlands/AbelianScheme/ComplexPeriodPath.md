# Étale transport of the torsion of a complex period basis

The setting is an abelian scheme `A` over a complex base `S`, a complex
exponential system, and a period neighborhood `N` of a complex point (the
structure `ComplexPeriodNeighborhood` of `ComplexPeriodFamiliesStatement`).
For each point `q` of the neighborhood, each positive order `n` and each
period basis vector `i`, `complexFamilyPeriodLevel` is the actual `n`-torsion
level structure of `A` over the point `q`. It is the image of the divided
period `exp(v_i(q)/n)` of the fiber exponential, transported by the fiber
comparison `fibreTorsionLinearEquiv`.

When `n` is invertible on the base and the torsion cover is finite étale,
each such torsion point is a complex point of the actual torsion scheme
`Tate.torsionCover`. These points depend continuously on `q`: the torsion
scheme maps to the abelian family by the kernel inclusion of
multiplication by `n`, a closed immersion, and the neighborhood supplies
the continuity of the divided period sections in the family.

Over an affine base smooth of some relative dimension, a path `γ` in the
neighborhood gives `complexPeriodNeighborhoodPath`, the isomorphism of
finite étale fiber functors from `complexFiberFunctorPath` along the image
path. The theorem `levelTransport_complexFamilyPeriodLevel` states that
`Tate.levelTransport` along this isomorphism carries the level at the
starting point to the level at the endpoint, for every basis vector. The
proof applies the lifting property of `complexFiberFunctorPath_eq_of_lift`
to the continuous torsion section along the path.

The local system of periods in this argument is described in SGA 7 I,
Exposé IX, §13.1.1–13.1.5. The comparison of finite étale covers of complex
schemes with their analytic covers is SGA 1, Exposé XII, §5.1.
