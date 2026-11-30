# Homomorphisms of abelian varieties extend to Néron models

The module `Langlands.AbelianScheme.NeronModelHomExtension` proves the Néron mapping property
for homomorphisms (Bosch–Lütkebohmert–Raynaud, *Néron Models*, 1.2, Definition 1, applied to
the smooth group scheme `N.group`). A homomorphism `f : A ⟶ A'` of
abelian varieties over the fraction field `L` of a discrete valuation ring `W` extends to a
homomorphism `F` of their Néron models. On the geometric special fibres, `F` restricts to
every pair of relative identity components. The module states both facts together as the
proposition `Langlands.AbelianScheme.NeronModelHomExtensionStatement` and proves it as the
theorem `Langlands.AbelianScheme.neronModelHomExtension`.

## Statement

`NeronModelHomExtensionStatement` quantifies over a discrete valuation ring `W` (universe `u`)
with fraction field `L`, abelian schemes `A`, `A'` over `Spec L` with Néron models
`N : NeronModel W L A` and `N' : NeronModel W L A'`, and a homomorphism `f : A ⟶ A'`. It
asserts that there is `F : N.group ⟶ N'.group` such that

- `AbelianScheme.commHom f ≫ N'.genericIso.hom =
  N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F`, so
  the generic fibre of `F`, transported along the identifications `genericIso` of the generic
  fibres of the Néron models with `A` and `A'`, is `f`; and
- for all commutative group schemes `J`, `J'` over `Spec k̄`, where `k̄` is
  `AlgebraicClosure (ResidueField W)`, and all homomorphisms
  `i : J ⟶ N.geometricSpecialFibre` and `i' : J' ⟶ N'.geometricSpecialFibre` that are relative
  identity components (`GroupScheme.IsRelativeIdentityComponent` of
  `CommGroupScheme.groupHom i` and of `CommGroupScheme.groupHom i'`), there is `φ : J ⟶ J'`
  with `φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F`.

## Contents

- `baseChange_map_surjective_of_neronModelPropertyBundle`: over a discrete valuation ring `V`
  with fraction field `K`, if `G` is a smooth group scheme and `H` is a group scheme whose
  structure morphism satisfies `NeronModelInfra.NeronModelPropertyBundle V K`, then every
  homomorphism of the generic fibres `G_K ⟶ H_K` is the base change of a homomorphism
  `G ⟶ H`. The proof is the one of `baseChange_map_surjective` in
  `Langlands/AbelianScheme/RelativeHomNeronExtension.lean`, with the Néron mapping property
  `neronMapping` and separatedness taken from the Néron property bundle instead of from an
  abelian scheme property bundle. The Néron mapping property extends the underlying morphism
  of the generic fibres to a morphism `G ⟶ H` over `V`. It respects the unit and the
  multiplication because their two sides are morphisms from the flat schemes `Spec V` and
  `G ×_V G` to the separated `H` that agree on the generic fibre
  (`genericFibre_map_injective`, `isMonHom_of_map`).
- `NeronModel.exists_hom_extension`: the first assertion of the statement. It applies the
  previous theorem to `N.group`, which is smooth (`N.property.smooth`), and `N'.group` with
  the homomorphism `N.genericIso.inv ≫ commHom f ≫ N'.genericIso.hom` of generic fibres.
- `NeronModel.exists_identityComponent_comp_eq`: the second assertion, for any homomorphism
  `F : N.group ⟶ N'.group`. It is `GroupScheme.IsRelativeIdentityComponent.exists_comp_eq`
  from `Langlands/GroupScheme/RelativeIdentityComponentMap.lean`, applied to the base change
  of `F` along `geometricSpecialPoint W`.
- `neronModelHomExtension` combines the two.
