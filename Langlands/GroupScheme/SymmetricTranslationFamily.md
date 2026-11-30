# The symmetric translation class as a function of a parameter

Let `G` be a group scheme over a scheme `S`. Let `X` (the test scheme) and
`A` (the parameter scheme) be schemes over `S`, with morphisms
`v : X → G` and `i : A → G` over `S`, and let `c` be a line-bundle class on
`G`. The scheme `space X A` is `X ×_S A`, with projections `first` and
`parameter`. For a section `a` of `A` over `S`, the morphism
`atSection X A a : X → X ×_S A` is `x ↦ (x, a)`.

## The family class

`familyClass G v i c` is the class on `X ×_S A` given by

`(v · i)^* c · (v · i⁻¹)^* c / ((v ∘ first)^* c)^2`.

Here `v · i` and `v · i⁻¹` are products in the group of `S`-morphisms
`X ×_S A → G`, of `v ∘ first` with `i ∘ parameter` or its inverse.

## Evaluation at sections

`pullback_atSection` computes the evaluation at a section `a` of `A`. Let
`t` be right translation of `G` by the section `i ∘ a`. The pullback of
the family class along `atSection X A a` is the symmetric translation
class `(t ∘ v)^* c · (t⁻¹ ∘ v)^* c / (v^* c)^2` on `X`.

`pullback_atUnit` states that this evaluation is trivial when `i ∘ e` is
the unit section of `G`, since then `t` is the identity.

## Base change

`pullback_along_baseChange` evaluates the family after a base change
`b : T → S`. Let `Z` be a scheme over `T` and `w : Z → X ×_S A` a morphism
over `S`. Suppose its parameter component is the composite of
`Z → T` with a section `a` of the base change `A_T`, followed by
`A_T → A`. Suppose also `v' : Z → G_T` lifts `v ∘ first ∘ w`. Let `c'` be the
pullback of `c` to `G_T` and `t'` right translation of `G_T` by the image
of `a`. Then `w^*` of the family class is
`(t' ∘ v')^* c' · (t'⁻¹ ∘ v')^* c' / (v'^* c')^2`.

The proof compares `T`-points of `G_T` with `S`-morphisms to `G` through
the bijection `baseChangePointsEquiv`. This bijection preserves
multiplication and inversion. The section `a` need not come from a
section of `A` over `S`.

This is the two-translate specialization of the parameter
calculation in Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §6.3, printed pp. 149–151.
