# Torsion of the symmetric translation class over a parameter field

The notation is that of the module `SymmetricTranslationFamily`. `G` is a
group scheme over a scheme `S`, and `X` (the test scheme) and `A` (the
parameter scheme) are schemes over `S`. `space X A = X ×_S A` has
projections `first` and `parameter`, and `familyClass G v i c` is the family
class on `X ×_S A` of a line-bundle class `c` on `G`, for `S`-morphisms
`v : X → G` and `i : A → G`.

## Points of a base-changed parameter scheme

Let `b : T → S` be a morphism and `A_T` the base change of `A` along `b`.

- `parameterPoint b p hp` is the section `(p, id_T)` of `A_T` over `T`
  given by a morphism `p : T → A` with `A.hom ∘ p = b`.
  `parameterPoint_fst` states that its composite with the projection
  `A_T → A` is `p`.
- `parameterPoint_unit` states the following. Let `e` be a section of `A`
  over `S` such that `i ∘ e` is the unit section of `G`. Then the section
  `parameterPoint b (e ∘ b)` of `A_T`, followed by the base change
  `A_T → G_T` of `i`, is the unit section of `G_T`.

## Torsion over a field-valued parameter point

`exists_pow_pullback_eq_one_of_field` states the following. Let `k` be a
field and `b : Spec k → S` a morphism. Let `A` be separated, geometrically
integral and locally of finite type over `S`. Let `e` be a section of `A`
over `S` with `i ∘ e` the unit section of `G`. Let `v : X → G` be an
`S`-morphism and `L` a line bundle on `G`. Let `p : Spec k → A` be a point
with `A.hom ∘ p = b`. Let `Z` be a smooth, quasi-compact and
quasi-separated `k`-scheme, and `w : Z → X ×_S A` an `S`-morphism, with `Z`
over `S` through `b`, whose parameter component is
`Z → Spec k` followed by `p`. Then for some `n > 0` the `n`-th power of the
pullback along `w` of `familyClass G v i [L]` is trivial.

The proof works over the base change `A_k` of `A` along `b`. This
`k`-scheme is separated, geometrically integral and locally of finite type,
with the rational points `parameterPoint b p` and
`parameterPoint b (e ∘ b)`. The second maps to the unit of `G_k` by
`parameterPoint_unit`. The `S`-morphism `v ∘ first ∘ w` corresponds to a
`k`-morphism `v' : Z → G_k`. Let `M` be the pullback of `L` to `G_k` and `t`
right translation of `G_k` by the image of `parameterPoint b p`. The
theorem `exists_symmetricTranslationPower_of_field` over `k` gives `n > 0`
and an isomorphism of `n`-th tensor powers of `(t ∘ v')^* M ⊗ (t⁻¹ ∘ v')^* M`
and `v'^* M ⊗ v'^* M`. By `pullback_along_baseChange` the pullback of the
family class along `w` is the class
`[(t ∘ v')^* M] · [(t⁻¹ ∘ v')^* M] / [v'^* M]^2`, whose `n`-th power is
therefore trivial.

This applies to the generic point of a parameter scheme in the
field comparison of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §6.3, printed pp. 149–152.
