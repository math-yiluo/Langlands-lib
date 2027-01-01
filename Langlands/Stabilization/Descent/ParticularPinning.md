# The geometric pinning of a particular host

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 379–380, construct the twisted group by restriction
of scalars from a pinned automorphism of a split group. The following
comparison spells out the geometric content of this construction. It
uses the particular models on pp. 381–382 and the rational origin of
`Host X`.

`Host.corrected` is the twist followed by conjugation by the rational
point `h.a`. The isomorphism `h.e` intertwines it with the restricted
pinned automorphism. Over an algebraic closure of the ground field `F`,
`h.projection τ` is the composite of the base change of `h.e`, the
embedding-product isomorphism of `AffineWeil`, and projection to the
factor obtained from `h.H` by the embedding `τ` of `h.E`.

`Host.Pinning` specifies a rational splitting of the actual group of
`X`. It includes Galois equivariance of normalized root homomorphisms
through `IsRationalSplitting`, and of the simple Lie vectors through
`vectors`. The corrected twist over the algebraic closure is the group
map of a pinned automorphism. All absolute roots are indexed by pairs
`(τ, j)` of embeddings and roots of `h.pin`. Simplicity is read on the
second index. The pairing is the pairing of `h.pin` within one factor
and vanishes between factors. Ordinary Galois action postcomposes `τ`,
whereas the twist acts on `j` through `h.θ`.

`Pinning.Compatible` requires each projection to restrict to a map of
the specified tori. A root with first index `τ` is the pullback along
that map of the scalar extension of its factor root. Coroots and simple
Lie vectors project to the corresponding extensions in their own
factor and to zero in every other factor. The Lie extension uses
`1 ⊗ X` for the algebra structure given by `τ`.

`ParticularPinningStatement` asserts existence of a compatible pinning
for each supplied host. This is a derived comparison statement. Its
geometric basis is the decomposition of the finite separable extension
after scalar extension as a product indexed by embeddings, with the
pinning of the product obtained one factor at a time. This module does
not prove the comparison.
