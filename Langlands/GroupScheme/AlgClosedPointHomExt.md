# Morphisms over an algebraically closed field are determined by rational points

Let `K` be an algebraically closed field. A `K`-point of a scheme `X` over `Spec K` is a section
`Over.mk (𝟙 (Spec K)) ⟶ X` of its structure morphism.

## Declarations

- `over_hom_ext_of_basePoints`: let `X` and `Y` be schemes over `Spec K`, with `X` reduced and
  locally of finite type and `Y` separated and locally of finite type. Two morphisms
  `f g : X ⟶ Y` over `Spec K` are equal if `p ≫ f = p ≫ g` for every `K`-point `p` of `X`.
- `hom_ext_of_basePoints`: let `H` and `G` be group schemes over `Spec K`, with `H` reduced and
  locally of finite type and `G` separated and locally of finite type. Two homomorphisms
  `f g : H ⟶ G` are equal if they agree on every `K`-point of `H`.

## Proof

This is the classical fact that a reduced scheme of finite type over an algebraically closed
field is determined by its rational points. The proof applies Mathlib's
`AlgebraicGeometry.ext_of_apply_eq` with the dense set `Set.univ`. That lemma uses that `X` is a
Jacobson space, so its closed points are dense, and reduces equality of the morphisms to
equality of their values at the closed points. For a closed point `x`, the section
`pointOfClosedPoint X.hom x hx` of `X` has image `x` (`pointOfClosedPoint_apply`). Hence the
hypothesis for that section gives `f x = g x`. Both morphisms commute with the structure
morphisms because they are morphisms over `Spec K`. The statement for group schemes follows
because a homomorphism of group objects is determined by its underlying morphism
(`Grp.hom_ext`).
