# Finite products of abelian schemes

The module `Langlands/AbelianScheme/FiniteProductAbelianScheme.lean` equips the
categorical product of a finite family of abelian schemes over a scheme `S`
with the structure of an abelian scheme in the sense of
`Langlands.AbelianScheme`: a commutative group scheme whose structure morphism
is smooth, proper and has geometrically connected fibres. The module is an
internal derivation from the Library's results on finite products of group
schemes. All declarations are in the namespace `Langlands.AbelianScheme`.

## Declarations

- `isCommMonObj_pi`: the finite product `GroupScheme.pi G` of commutative
  group schemes is commutative.
- `pi A`: for a finite index type `I : Type u` and `A : I → AbelianScheme S`,
  the abelian scheme whose underlying group scheme is
  `GroupScheme.pi fun i => (A i).toGrp`. For empty `I` this is the trivial
  abelian scheme `S`.
- `pi_toGrp`: the underlying group scheme of `pi A` is that product (true by
  definition).

## Proofs

Commutativity is checked on points: `GroupScheme.piPointsEquiv` identifies the
points of the product with families of points of the factors, multiplicatively,
and points of each factor commute. Smoothness and geometric connectedness of
the product come from `smooth_geometricallyConnected_pi`, and properness from
`prop_pi_hom @IsProper`; `prop_pi_hom` states that a property of morphisms
of schemes stable under composition and base change, containing identities and
respecting isomorphisms passes from the structure morphisms of the factors to
that of a finite product. The option `backward.isDefEq.respectTransparency false` on
`pi` lets Lean find the instances needed by `prop_pi_hom` for `@IsProper`.
