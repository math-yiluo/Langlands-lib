# An integral model of the generic dynamic unipotent subgroup

All rings and schemes use one universe `u`. This module builds, from an integral
cocharacter of a supplied integral model, an integral model of the dynamic unipotent
subgroup of the generic cocharacter, together with its closed model morphism into the
ambient model. It is the unipotent analogue of the centralizer construction in
`IntegralModel.DynamicCentralizer`.

## The integral dynamic unipotent subgroup as a model

In the namespace `DynamicUnipotent`, `R` is a domain with fraction field `K`,
`M : IntegralModel R K G`, `χ : Gm(Spec R) ⟶ M.group` is a cocharacter, and
`p : P ⟶ G` is a closed subgroup (`IsClosedSubgroup p`) whose range, read in the generic
fibre of the model through `M.genericIso.inv`, is the dynamic unipotent subgroup of the
base-changed cocharacter:

```text
range (p ≫ M.genericIso.inv)
  = Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ).
```

- `isRepresentedBy_generic` records that `p ≫ M.genericIso.inv` represents that
  subgroup functor.
- `genericIso` is the isomorphism from the generic fibre of the Library unipotent
  scheme `Dynamic.Affine.unipotentScheme χ` to `P`. Base change of the unipotent
  inclusion represents the unipotent subgroup of the base-changed cocharacter
  (`Dynamic.isRepresentedBy_unipotent_baseChange`), and two representatives of one
  subgroup functor are isomorphic (`isoOfIsRepresentedBy`).
- `genericIso_hom_comp` states that this isomorphism followed by `p` equals the generic
  fibre of `Dynamic.Affine.unipotentHom χ` followed by `M.genericIso.hom`.
- Assuming `M.group` is smooth over `Spec R`, `smooth_unipotentScheme` states that
  `Dynamic.Affine.unipotentScheme χ` is smooth over `Spec R` (`dynamicSmooth_ring`).
- `model` is the `IntegralModel R K P` with group `Dynamic.Affine.unipotentScheme χ` and
  generic identification `genericIso`. It is affine because the unipotent inclusion is a
  closed immersion into the affine `M.group`, and flat and locally of finite type because
  it is smooth.
- `inclusion` is the model morphism `model ⟶ M` over `p` given by
  `Dynamic.Affine.unipotentHom χ`; `isClosedSubgroup_inclusion` records that it is a
  closed subgroup.

## Valued fields

Now `F` is a field with a valuative relation, `𝒪[F]` its valuation ring,
`M : IntegralModel 𝒪[F] F G` with `G` affine, and `χ` a cocharacter of `M.group`.
`range_unipotentHom_genericCocharacter` states that the Library unipotent inclusion of
the generic cocharacter `M.genericCocharacter χ`, followed by `M.genericIso.inv`, has
range the dynamic unipotent subgroup of the base-changed cocharacter of `χ`. This is the
presentation hypothesis of the previous section for `p` the unipotent inclusion of
`M.genericCocharacter χ`, which is a closed subgroup by
`Dynamic.Affine.isClosedSubgroup_unipotentHom`. The proof transports the representation
along the generic identification (`Dynamic.unipotent_eq_comap_of_iso`).

## Provenance

This is the integral model of the unipotent subgroup `U_G(λ)` attached to a cocharacter,
obtained by applying the dynamic construction over the base ring. The construction is internal to the Library and mirrors the published
`DynamicParabolic` and `DynamicCentralizer` modules; the Lean statements are not quoted
from a published source.
