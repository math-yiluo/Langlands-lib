# Zariski gluing of relative Lie schemes

`relativeVectorGluing` proves `RelativeVectorGluingStatement` for any group
scheme `G` over a scheme `S` in universe `u`. Suppose that over each member
of an open cover indexed in `Type u`, the base change of `G` admits a
`RelativeVector`. Then `G` admits a `RelativeVector` over `S`. Affineness
here is a property of the representative's structure map to `S`.

## Proof

Let `F` be `relativeKernelPresheaf G`. On a test scheme `T` over `S` its
points are maps from the split thickening `T[ε]` to `G` restricting to the
identity at `ε = 0`, with a universe lift for `schemeYoneda`.

Choose a local model `V i` on each open `Uᵢ` and write `X i` for its
underlying scheme over `Uᵢ`. The isomorphism `RelativeVector.yonedaIso`
represents the kernel of the pulled-back group by `X i`. Composing with
`relativeKernelBaseChangeIso` for `Uᵢ → S` gives the isomorphism `e i` from
the represented presheaf of `X i` to the restriction of `F`. This works on
all schemes over `Uᵢ`. In particular, every chart represents a restriction
of the same functor, so no choice of transition maps is required.

By `relativeKernelPresheaf_isSheaf` for the Zariski topology, `F` is a
sheaf on the slice over `S`. Thus `LocalRepresentation.exists_representation_zariski`
gives a scheme `Y` over `S` and a representing isomorphism `a` for `F`.
Each pullback of `Y` to `Uᵢ` is isomorphic to `X i` by the two representations
of the restricted functor. Since each `X i → Uᵢ` is affine, applying
`LocalRepresentation.property_of_local_representations` to `IsAffineHom`
shows that `Y → S` is affine.

Finally `RelativeVector.ofYonedaIso` turns `a` and this affineness proof
into the required model. It uses `RelativeVector.ofPoints` to construct
the action morphism by conjugation on the universal pair of points. On
every test `T`, a point `g` of `G` acts on a kernel point `x` by
`(g ∘ p) x (g ∘ p)⁻¹`, where `p` projects `T[ε]` to `T`. The construction
supplies the left action laws as well as this formula.
