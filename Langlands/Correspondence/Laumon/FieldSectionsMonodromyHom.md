# Derived sections over a separable closure and the stalk of a lisse sheaf

Module `Langlands.Correspondence.Laumon.FieldSectionsMonodromyHom`. It contains
auxiliary constructions and lemmas only; it states no result of the literature.
It builds on `SchemeSectionsTransport` (the transport `schemeSectionsTransport`
and its bijectivity criterion `bijective_schemeSectionsRestrict`), on
`SepClosedSectionsHomology` (the identification `sepClosedSectionsHomology` at a
separably closed point), on `TraitGenericFibreComparisonIso` (coefficient
sections over a strictly henselian local scheme), on `FieldMonodromy`,
`FieldMonodromyStalk` and `FieldMonodromyArtinSchreier` (the geometric point
`fieldGeometricPoint`, the automorphisms `fieldGaloisSpecIso` and
`fieldMonodromy_eq_galoisGlobalSections`), and on the `ℓ`-adic API of the
`weil-conjectures` package: the equivalence `adicSheafEquivCondensedMod` of
`ℓ`-adic sheaves with module objects, `condensedSectionOfAdicSection`,
`adicGlobalSectionOfHom`, `galoisGlobalSections` and
`galoisGlobalSections_globalSectionOfModHom`.

## Setting

`Λ` is the condensed ring `Profinite.padicAlgClRingObj ℓ` of `ℚ̄_ℓ`. Let `K` be a
field, `Ω` a separable closure of `K` and `Ω̄ = AlgebraicClosure Ω`. Let `C` be an
object of the derived category of module objects over `condensedRingObj Λ (Spec K)`
on the pro-étale site of `Spec K`, `G` a lisse `ℓ`-adic sheaf on `Spec K`, `n ∈ ℤ`,
and `φ : Hⁿ(C) ≅ G` an isomorphism with the module object of `G`
(`(adicSheafEquivCondensedMod ℓ (Spec K)).functor.obj G.obj`). Write
`q = specFieldMap K Ω : Spec Ω ⟶ Spec K`, `p = specFieldMap Ω Ω̄` and
`π : Spec Ω ⟶ Spec ℤ`.

## Restriction to the algebraic closure

- `isIso_coefficientSections_algebraicClosure_unit`: for a separably closed
  field `Ω`, coefficient sections over `Spec Ω` invert the unit of the adjunction
  `p^* ⊣ p_*`. The spectrum of `Ω` is a one-point strictly henselian local scheme,
  so this is `isIso_coefficientSections_unit`.
- `isIso_specZCoefficientSections_algebraicClosure_unit`: the same for the unit
  of the derived adjunction, after derived direct image to `Spec ℤ` and derived
  coefficient sections (`isIso_rightDerivedCoefficientSections_map_derivedUnit`
  and the naturality of `rightDerivedLowerStarCompCoefficientSectionsIso`).
- `bijective_schemeSectionsTransport_algebraicClosure`: transport along `p` is
  bijective, by `bijective_schemeSectionsRestrict` and the previous statement.

## Pullback of global sections

- `upperStarSectionMap_comp_map`: the pullback of global sections
  `upperStarSectionMap` along `a` with `a ≫ b = t` is natural in the module: it
  commutes with postcomposition by `b^*(f)` and `t^*(f)`.

## The two models of an `ℓ`-adic sheaf

For `x : S ⟶ T` and an `ℓ`-adic sheaf `H` on `T`,
`adicSectionOfCondensedSection x H` sends a global section of the pullback of the
module object of `H` to a global section of the pullback `x^*ᵃ H`. It is the
preimage, under the fully faithful functor of the equivalence
`adicSheafEquivCondensedMod ℓ S`, of the section composed with the isomorphisms
`adicSheafEquivCondensedModTensorUnitIso` and `adicUpperStarCompCondensedModIso`.

- `condensedSectionOfAdicSection_adicSectionOfCondensedSection`,
  `adicSectionOfCondensedSection_condensedSectionOfAdicSection`: it is inverse
  to `condensedSectionOfAdicSection`.
- `bijective_adicSectionOfCondensedSection`: hence it is bijective.
- `adicSectionOfCondensedSection_upperStarSectionMap`: for `σ : S ⟶ S` with
  `σ ≫ x = x`, it carries `upperStarSectionMap` along `σ` to
  `adicUpperStarSectionMap` along `σ`, by
  `condensedSectionOfAdicSection_adicUpperStarSectionMap`.

## The geometric point in the form of a general separably closed field

The spectrum `Spec Ω̄` can be formed from the commutative ring structure of
`AlgebraicClosure Ω` in two ways: directly, as in `fieldGeometricPoint` and
`fieldGaloisSpecIso`, or as the ring underlying the field `Ω̄`, as in statements
about an arbitrary (separably closed) field such as `sepClosedSectionsHomology`
and `specFieldMap`. The two forms are definitionally equal. The module states its
module-level constructions over the second form, so that they match those
statements syntactically:

- `fieldGeometricPoint' K Ω : Spec Ω̄ ⟶ Spec K` is `fieldGeometricPoint K Ω`, and
  `fieldGaloisSpecHom' σ` is `(fieldGaloisSpecIso σ).hom`, both with `Spec Ω̄`
  formed from the field `Ω̄`.
- `fieldGaloisSpecHom'_over`: `fieldGaloisSpecHom' σ` lies over the geometric
  point.
- `specFieldMap_comp_specFieldMap`: `p ≫ q = fieldGeometricPoint' K Ω`.
- `specFieldMap_comp_specMap_galois`: for `σ ∈ Gal(Ω/K)`,
  `p ≫ Spec σ = fieldGaloisSpecHom' σ ≫ p`, that is, the extension
  `fieldGaloisLift K Ω σ` of `σ` to `Ω̄` restricts to `σ`
  (`AlgEquiv.restrictNormal_commutes`).

## The identification with the stalk

Write `x̄ = fieldGeometricPoint' K Ω`.

`fieldSectionsCondensedSection ℓ K Ω C G n φ` sends a morphism
`u : Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω` to the global section

  `sepClosedSectionsHomology ℓ x̄ n C (schemeSectionsTransport Λ p _ n u) ≫ x̄^*(φ)`

of the pullback `x̄^*` of the module object of `G`: transport `u` to `Spec Ω̄`,
pass to the global section of `x̄^* Hⁿ(C)`, and compose with `φ`.

- `bijective_fieldSectionsCondensedSection`: it is bijective, as a composite of
  the bijections `bijective_schemeSectionsTransport_algebraicClosure`,
  `bijective_sepClosedSectionsHomology` and composition with an isomorphism.
- `fieldSectionsCondensedSection_transport`: for `σ ∈ Gal(Ω/K)`, it carries the
  transport along `Spec σ` (over `q`) to `upperStarSectionMap` along
  `fieldGaloisSpecHom' σ`. The proof combines `schemeSectionsTransport_comm` for
  the square `p ≫ Spec σ = fieldGaloisSpecHom' σ ≫ p`,
  `sepClosedSectionsHomology_transport` and `upperStarSectionMap_comp_map`.

`fieldSectionsMonodromyHom ℓ K Ω C G n φ` is the composite

  `u ↦ adicGlobalSectionOfHom (adicSectionOfCondensedSection x̄ G (fieldSectionsCondensedSection … u))`,

with values in the global sections of `(fieldGeometricPoint K Ω)^*ᵃ G`, the stalk
of `G` at the geometric point on which `fieldMonodromy` acts.

- `bijective_fieldSectionsMonodromyHom`: it is bijective
  (`bijective_globalSectionOfModHom`, `bijective_adicSectionOfCondensedSection`,
  `bijective_fieldSectionsCondensedSection`).
- `fieldSectionsMonodromyHom_galoisGlobalSections`: for `σ ∈ Gal(Ω/K)`, it
  carries the transport along `Spec σ` to the action
  `galoisGlobalSections (fieldGaloisSpecIso σ).hom (fieldGeometricPoint K Ω) _ G`
  on global sections. The proof uses
  `fieldSectionsCondensedSection_transport`,
  `adicSectionOfCondensedSection_upperStarSectionMap` and
  `galoisGlobalSections_globalSectionOfModHom`.
- `fieldSectionsMonodromyHom_fieldMonodromy`: the same with the monodromy action
  `fieldMonodromy ℓ K Ω G σ` on the stalk, by
  `fieldMonodromy_eq_galoisGlobalSections`.
