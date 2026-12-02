# Composites of admissible maps (KP Fact 14.0.2): proof

Module `Langlands.Geometry.Building.Admissible.CompositionProof`, namespace
`Langlands.Geometry.Building`.

This module proves the statement `AdmissibleCompositionStatement` of module
`Langlands.Geometry.Building.Admissible.CompositionStatement`, at arbitrary universe `u`, as the
theorem `admissibleComposition`. No premise is added to the statement.

## Declarations

Throughout, `F` is a nonarchimedean local field, `G₁`, `G₂`, `G₃` are affine group schemes over
`F` with building data `B₁`, `B₂`, `B₃` (`ValuationBuildingData`), and `f₁ : G₁ ⟶ G₂`,
`f₂ : G₂ ⟶ G₃` are homomorphisms. The first three declarations are in the namespace
`Langlands.Geometry.Building.ValuationBuildingData`.

- `IsChartTorusMap.comp`: from `IsChartTorusMap B₁ B₂ f₁ g h φ₁` and
  `IsChartTorusMap B₂ B₃ f₂ h h' φ₂` it follows that
  `IsChartTorusMap B₁ B₃ (f₁ ≫ f₂) g h' (φ₁ ≫ φ₂)`.
- `IsAdmissibleMap.comp`: if `Φ₁ : B₁.ReducedBuilding → B₂.ReducedBuilding` satisfies
  `IsAdmissibleMap B₁ B₂ f₁ Φ₁` and `Φ₂ : B₂.ReducedBuilding → B₃.ReducedBuilding` satisfies
  `IsAdmissibleMap B₂ B₃ f₂ Φ₂`, then `IsAdmissibleMap B₁ B₃ (f₁ ≫ f₂) (Φ₂ ∘ Φ₁)`.
- `IsAdmissibleEnlargedMap.comp`: the same for maps of enlarged buildings and
  `IsAdmissibleEnlargedMap`.
- `admissibleComposition : AdmissibleCompositionStatement.{u}`: the conjunction of the last two
  results, for arbitrary `F`, `G₁`, `G₂`, `G₃`, `B₁`, `B₂`, `B₃`, `f₁`, `f₂`.

## Proofs

The proof uses only the definitions of `IsChartTorusMap`, `IsAdmissibleMap` and
`IsAdmissibleEnlargedMap` in `Langlands.Geometry.Building.Admissible.Maps` (KP Definition
14.0.1), as the source indicates.

*Rational points.* `rationalPoints.map a` is postcomposition of a section `Spec F → H₁` with the
underlying morphism of `a`, so `rationalPoints.map_comp_apply` is associativity of composition
(`Grp.comp_hom_hom`, `Category.assoc`).

*Chart tori.* `IsChartTorusMap B B' f g h φ` is the equation
`B.i ≫ (G.innerIso g).hom ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom` of
homomorphisms `B.S → H`. Given the two equations for `f₁` and `f₂`, rewrite
`B₁.i ≫ (G₁.innerIso g).hom ≫ f₁ ≫ f₂` with the first, reassociate, and rewrite the factor
`B₂.i ≫ (G₂.innerIso h).hom ≫ f₂` with the second. This gives
`CommGroupScheme.groupHom φ₁ ≫ CommGroupScheme.groupHom φ₂ ≫ B₃.i ≫ (G₃.innerIso h').hom`, and
`CommGroupScheme.groupHom (φ₁ ≫ φ₂)` is `CommGroupScheme.groupHom φ₁ ≫ CommGroupScheme.groupHom φ₂`
by definition (the proof closes with `rfl`).

*Admissible maps.* Equivariance: `Φ₂ (Φ₁ (g • y)) = Φ₂ (f₁(g) • Φ₁ y) = f₂(f₁(g)) • Φ₂ (Φ₁ y)`
by the fields `map_smul` of the two hypotheses, and `f₂(f₁(g)) = (f₁ ≫ f₂)(g)` by
`rationalPoints.map_comp_apply`. Apartments: for `g ∈ G₁(F)`, the field `apartment` of the
hypothesis on `Φ₁` gives `h ∈ G₂(F)`, `φ₁ : B₁.S ⟶ B₂.S` and a chart map `a₁` of apartments, and
the same field of the hypothesis on `Φ₂`, applied at `h`, gives `h' ∈ G₃(F)`,
`φ₂ : B₂.S ⟶ B₃.S` and `a₂`. The witnesses for `Φ₂ ∘ Φ₁` at `g` are `h'`, `φ₁ ≫ φ₂` and
`a₂ ∘ a₁`:

- `IsChartTorusMap B₁ B₃ (f₁ ≫ f₂) g h' (φ₁ ≫ φ₂)` is `IsChartTorusMap.comp`;
- `Φ₂ (Φ₁ (B₁.translatedApartmentMap g x)) = B₃.translatedApartmentMap h' (a₂ (a₁ x))` by the two
  apartment equations (with `enlargedTranslatedApartmentMap` in the enlarged case);
- for `v ∈ V(S₁)`, `a₂ (a₁ ([v] +ᵥ x)) = [cocharacterMapReal φ₂ (cocharacterMapReal φ₁ v)] +ᵥ
  a₂ (a₁ x)` by the two equivariance equations, where `[·]` is the quotient map to the
  translation space `TranslationSpace` in the reduced case and `enlargedTranslation` in the
  enlarged case; and `cocharacterMapReal (φ₁ ≫ φ₂) = (cocharacterMapReal φ₂).comp
  (cocharacterMapReal φ₁)` is `cocharacterMapReal_comp` (module
  `Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly`).

The reduced and the enlarged cases have the same proof. `admissibleComposition` introduces the
data of the statement and applies `IsAdmissibleEnlargedMap.comp` and `IsAdmissibleMap.comp`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 and
Fact 14.0.2 (printed p.490 / PDF p.521). The source records Fact 14.0.2 without proof; the proof
above unfolds Definition 14.0.1 for the composite.
