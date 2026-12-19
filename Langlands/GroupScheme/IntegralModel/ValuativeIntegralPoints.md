# Integral points through the valuative criterion

This module compares the integral points of two integral models along a model
homomorphism that satisfies the valuative criterion. The mathematics is the
existence half of the valuative criterion for universal closedness (Stacks
Project, Tag 01KF), in the form Mathlib states it:
`UniversallyClosed.eq_valuativeCriterion` says that a morphism of schemes is
universally closed exactly when it is quasi-compact and satisfies
`ValuativeCriterion.Existence`.

## Declarations

- `Langlands.GroupScheme.baseChangeSectionHom_eq_point_iff`: for a morphism of
  schemes `b : T ⟶ S`, a section `x` of a group scheme `G` over `S` and a
  section `z` of its base change over `T`, the restriction
  `baseChangeSectionHom b G x` equals `z` exactly when `b ≫ x.left` is the
  underlying morphism of the `b`-point `baseChangeBasePointsEquiv b G z` of `G`.
- `Langlands.GroupScheme.IntegralModel.integralPointMap_eq`: the integral-point
  map of an integral model `M` is the base change of sections along
  `Spec K ⟶ Spec R`, followed by the chosen generic isomorphism
  `M.genericIso`. This holds by definition.
- `Langlands.GroupScheme.IntegralModel.Hom.mem_integralPoints_of_existence`:
  let `R` be a valuation ring with fraction field `K`, `M` and `N` integral
  models over `R` of groups `G` and `H` over `K`, and `φ : M.Hom N f` a
  homomorphism of models extending `f : G ⟶ H`. If the underlying morphism of
  schemes of `φ` satisfies `ValuativeCriterion.Existence`, then every rational
  point `g` of `G` whose image `f g` is an integral point of `N` is an
  integral point of `M`.
- `Langlands.GroupScheme.IntegralModel.Hom.comap_integralPoints_of_universallyClosed`:
  with `R`, `M`, `N`, `φ` as above and the underlying morphism of `φ`
  universally closed,
  `N.integralPoints.comap (rationalPoints.map f) = M.integralPoints`.

## Proof

For `Hom.mem_integralPoints_of_existence`, write `η : Spec K ⟶ Spec R` for the
generic point and choose an `R`-point `y` of `N.group` with
`N.integralPointMap y = f g`. Transport `g` through the inverse of
`M.genericIso` and the base-point correspondence
`baseChangeBasePointsEquiv η M.group`. This gives a `K`-valued point
`x₀ : Spec K ⟶ M.group` over `η`. The compatibility `φ.generic_comm` of `φ`
with `f` and the two generic isomorphisms, together with
`baseChangeBasePointsEquiv_comp`, turns the equality
`N.integralPointMap y = f g` into the commutative square
`x₀ ≫ φ = η ≫ y` of schemes. This is a `ValuativeCommSq` for `φ`. The
valuative existence property gives a lift `l : Spec R ⟶ M.group` with
`η ≫ l = x₀` and `l ≫ φ = y`. Since `y` is a section of `N.group` and `φ` lies
over `Spec R`, `l` is a section of `M.group`. By `baseChangeSectionHom_eq_point_iff`
and `η ≫ l = x₀`, its integral point is `g`.

For `Hom.comap_integralPoints_of_universallyClosed`, the valuative existence
property comes from `UniversallyClosed.eq_valuativeCriterion`. This gives the
inclusion of the preimage in `M.integralPoints`. The reverse inclusion is
`IntegralModel.Hom.map_mem_integralPoints`: a model homomorphism carries
integral points to integral points.
