# Shifts of the derived cone triangle of a unit

Module `Langlands.CategoryTheory.DerivedUnitConeShift`, namespace `Langlands.DerivedCone`.

## Setting

Let `i : 𝒜 ⥤ 𝒮`, `j : 𝒜 ⥤ 𝒢` and `r : 𝒢 ⥤ 𝒜` be additive functors between abelian categories with
derived categories, with an adjunction `adj : j ⊣ r`. Let `Li` and `Lj` be functors on derived
categories with isomorphisms `αi`, `αj` to the levelwise functors on the homotopy category, and
let `adj' : Lj ⊣ R(r)` be an adjunction with the right derived functor `R(r)` whose counit is
compatible with the counit of `adj` on the homotopy category (hypothesis `hε`; this holds for the
derived adjunction). The module `Langlands.CategoryTheory.DerivedUnitCone` identifies the first two
vertices of the derived cone triangle of the whiskered unit `whiskeredUnit i adj : i ⟶ (j ⋙ r) ⋙ i`
with `Li` (`unitConeπ₁Iso`) and with `Lj ⋙ R(r) ⋙ Li` (`unitConeπ₂Iso`).

## Main results

The file computes the first two components of the shift isomorphism
`derivedConeTriangleShiftIso (whiskeredUnit i adj) n` (module
`Langlands.CategoryTheory.DerivedConeTriangleShift`) under these identifications, when `Li`, `Lj`
and `R(r)` commute with the shifts, `adj'` commutes with the shifts, and the induced isomorphisms
`objQNatIso` of `Li` and `Lj` respect the shift structures.

- `unitConeπ₁Iso_shift`: the first component is the shift compatibility of `Li`.
- `unitConeπ₂Iso_shift`: for `n.negOnePow = 1`, the second component is the shift compatibility of
  `Lj ⋙ R(r) ⋙ Li`.

## Proofs

Both results are instances of `derivedConeTriangleShiftIso_hom₁` and
`derivedConeTriangleShiftIso_hom₂`, with the maps `N I` given on K-injective complexes by the
inverses of `objQIso i Li αi I` and of `nearbyKInjectiveIso αi αj I`. What remains is the shift
compatibility of these maps.

- `objQIso_hom_shift` and `objQIso_inv_shift` restate the shift compatibility of `objQNatIso`
  componentwise.
- `rightDerivedFunctorObjQIso_inv_eq` writes the inverse of `R(r) (Q J) ≅ Q (r J)`, for K-injective
  `J`, as the adjunct under `adj'` of `Lj (Q (r J)) ≅ Q (j (r J)) ⟶ Q J`, the image of the counit
  of `adj` on complexes; it is derived from `hε` and the triangle identities of `adj'`.
- `rightDerivedFunctorObjQIso_inv_shift` then follows from the shift compatibility of the unit of
  `adj'` (Mathlib's `Adjunction.CommShift.shift_unit_app`) and of the counit of `adj` on complexes
  (`mapHomologicalComplex_counit_shift`), through the chases `unit_shift_chase` and
  `counit_shift_chase`.
- `pushPullKInjectiveIso_inv_shift` and `nearbyKInjectiveIso_inv_shift` compose these
  compatibilities along `Lj`, `R(r)` and `Li`, using
  `mapHomologicalComplex_comp₃_commShiftIso` (the shift compatibility of `(j ⋙ r) ⋙ i` on
  complexes is the composite of those of the factors) and `nearby_commShiftIso_hom_app` (the same
  for `Lj ⋙ R(r) ⋙ Li`).

## Origin

The cone of the unit `i ⟶ i r j` of an adjunction, taken in derived categories, is the
construction of vanishing cycles as the cone of the specialization map (SGA 7 XIII (2.1.2)). The
file shows that the shift structures of the derived functors involved are the ones carried by the
first two vertices of the shifted cone triangle.
