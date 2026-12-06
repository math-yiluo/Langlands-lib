# Linearity of the identification of sections over a separable closure with a stalk

Module `Langlands.Correspondence.Laumon.FieldSectionsMonodromyLinear`. It contains
auxiliary lemmas only; it states no result of the literature. It shows that the
identification `fieldSectionsMonodromyHom` of the module
`FieldSectionsMonodromyHom` is additive and `ℚ̄_ℓ`-linear. Scalars act on its
source by precomposition with the multiplication by a constant scalar on
`Lπ^*(Λ[-n])` (`pointUnitScalar` of the module `PointUnitEnd`), and on its target,
the stalk of a lisse sheaf, by the `ℚ̄_ℓ`-module structure of global sections. The
module also uses the `ℓ`-adic API of the `weil-conjectures` package: the
`Additive` instance of the functor of `adicSheafEquivCondensedMod`,
`adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom`,
`adicSheafEquivCondensedModTensorUnitIso_eq`, `AdicSheaf.smul_comp`,
`adicGlobalSectionOfHom_comp_smul` and `globalSectionOfModHom_add`.

## Setting

`Λ` is a commutative condensed ring; from the section `SepClosed` on it is the
condensed ring `Profinite.padicAlgClRingObj ℓ` of `ℚ̄_ℓ`. For a scalar
`c ∈ ℚ̄_ℓ`, `Profinite.PadicAlgCl.constRingHom ℓ c` is the corresponding constant
global section of `Λ`. `K`, `Ω`, `Ω̄`, `C`, `G`, `n`, `φ` and the geometric point
`fieldGeometricPoint' K Ω` are as in the module `FieldSectionsMonodromyHom`.

## Diagram chases

- `comp_comp_comp_comp_eq_of_comm`: if `r ≫ e₁ = e₁ ≫ b`, `b ≫ e₂ = e₂ ≫ c` and
  `c ≫ e₃ = e₃ ≫ d`, then `((e₁ ≫ e₂) ≫ e₃) ≫ d = r ≫ (e₁ ≫ e₂) ≫ e₃`.
- `comp_comp_eq_comp_of_comm`: if `a ≫ d = r ≫ a` and `dy = d ≫ y`, then
  `a ≫ dy ≫ z = r ≫ a ≫ y ≫ z`.

They are stated in an arbitrary category and applied to derived and module
categories with `exact`, which avoids rewriting inside large derived-category
terms.

## The steps of the construction

- `schemeSectionsTransport_add`, `schemeSectionsTransport_precomp`: transport is
  additive and commutes with precomposition by `Lπ^*(m)` for an endomorphism `m`
  of `Λ[-n]` on `Spec ℤ`. Both follow from the corresponding statements
  `schemeSectionsRestrict_add` and `schemeSectionsRestrict_precomp` for
  restriction.
- `homologyPointUnitIso_inv_comp_map_pointUnitScalar`: on a point
  `P = Spec F` with `F` a field, the isomorphism `homologyPointUnitIso` from
  `Hⁿ(Lπ^*(Λ[-n]))` to the regular module `Λ_P` carries `Hⁿ` of the multiplication
  by a constant scalar `s` to the multiplication by `s`, that is, to
  `Mod.regularEndRingHom (condensedRingScalarSections Λ P s)`. The isomorphism is
  the composite of `Hⁿ` of `pointUnitShiftIso`, the shift isomorphism of the
  homology functors and `singleFunctorCompHomologyFunctorIso`. The proof applies
  `comp_comp_comp_comp_eq_of_comm` to `pointUnitShiftIso_inv_comp_map` and the
  naturality of the other two isomorphisms.
- `sepClosedSectionsHomology_add`, `sepClosedSectionsHomology_precomp`: the
  identification `sepClosedSectionsHomology` is additive, because `Hⁿ` is additive.
  It carries precomposition with `pointUnitScalar n s` to precomposition with the
  multiplication by `s` on the unit, by the previous item and
  `comp_comp_eq_comp_of_comm`.
- `condensedRingScalarSections_padicAlgCl`: the constant scalar `c` of `Λ_S`
  written with `condensedRingScalarSections` and with `CondensedRing.constRingHom`.
  The two terms are definitionally equal.
- `adicSectionOfCondensedSection_add`, `adicSectionOfCondensedSection_smul`: the
  passage `adicSectionOfCondensedSection` from global sections of module objects to
  global sections of `ℓ`-adic sheaves is additive. It carries precomposition with
  the multiplication by `c` on the unit module object to precomposition with
  `AdicSheaf.smul c` on the unit `ℓ`-adic sheaf. Both are checked after applying
  the faithful functor of `adicSheafEquivCondensedMod`. The scalar statement uses
  `adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom` together with
  `adicSheafEquivCondensedModTensorUnitIso_eq`.
- `adicGlobalSectionOfHom_smul_comp`: the global section of
  `AdicSheaf.smul c ≫ v` is `c` times the global section of `v`
  (`AdicSheaf.smul_comp` and `adicGlobalSectionOfHom_comp_smul`).

## The identification

- `fieldSectionsCondensedSection_add`, `fieldSectionsCondensedSection_smul`: the
  global section `fieldSectionsCondensedSection` of the module object is additive
  in `u`. Precomposing `u` with `pointUnitScalar n c` precomposes the section with
  the multiplication by `c` on the unit of `Spec Ω̄`.
- `fieldSectionsMonodromyHom_add`: `fieldSectionsMonodromyHom (u + u')` is
  `fieldSectionsMonodromyHom u + fieldSectionsMonodromyHom u'`.
- `fieldSectionsMonodromyHom_smul`: for `c ∈ ℚ̄_ℓ`,
  `fieldSectionsMonodromyHom (pointUnitScalar n c ≫ u)` is
  `c • fieldSectionsMonodromyHom u`.

Both statements about `fieldSectionsMonodromyHom` are proved by chaining the
statements for the individual steps.
