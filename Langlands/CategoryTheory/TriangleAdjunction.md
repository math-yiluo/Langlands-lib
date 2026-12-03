# Adjunctions on categories of triangles

For categories with integer shifts, `mapTriangleNatTrans` applies a
shift-compatible natural transformation between shift-commuting
functors at the three vertices of a triangle. Naturality proves
commutation with the first two arrows. Naturality and shift
compatibility give the equation for the connecting morphism.

`mapTriangleAdjunction` lifts an adjunction compatible with the
integer shifts to the categories of triangles. It applies
`mapTriangleNatTrans` to the unit and counit, using the identity and
composition comparisons of `Functor.mapTriangle`. The two
adjunction identities then hold at every vertex by the identities
of the original adjunction. The component formulas identify the
unit and counit with those of the original adjunction.
