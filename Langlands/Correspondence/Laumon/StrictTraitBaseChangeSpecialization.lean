import Langlands.Correspondence.Laumon.StrictTraitBaseChange
import Langlands.Correspondence.Laumon.NearbySpecializationProof

/-!
# Specialization under the strict chart base change

The theorem `strictChartBaseChangeSpecialization_proof` proves
`StrictChartBaseChangeSpecializationStatement`. For compatible maps `ι₀ = ι₁ ∘ r` of two
arithmetic bases to the strict end ring, the maps of special fibres, of generic fibres over `K^nr`
and of geometric generic fibres induced by the identification of the strict charts are
isomorphisms, the pullback exchange of the comparison of nearby-cycles models is invertible, and
the comparisons of special restrictions and of nearby cycles are isomorphisms intertwining the two
specialization maps. The last square is deduced from the naturality of `chartSpecialization` in
the complex and its compatibility with pullback exchanges, two clauses of
`nearbySpecializationNaturality`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 80000

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open private CoefficientDerivedCategory derivedPullback originalInput extendedInput
  inputComparison specialInputComparison nearbyInputComparison exchangeIsIso
  specializationSquare from Langlands.Correspondence.Laumon.StrictTraitBaseChange

section Abstract

/-- The diagram chase behind the specialization square: `nearby = E ≫ Ψe` and
`special = P ≫ Le`, with the two squares `x ≫ E = P ≫ S` and `S ≫ Ψe = Le ≫ sp`. -/
private theorem specialization_square_chase {C : Type*} [Category C] {o₁ o₂ o₃ o₄ o₅ o₆ : C}
    {x : o₁ ⟶ o₂} {nearby : o₂ ⟶ o₄} {special : o₁ ⟶ o₆} {sp : o₆ ⟶ o₄}
    {E : o₂ ⟶ o₃} {Ψe : o₃ ⟶ o₄} {P : o₁ ⟶ o₅} {S : o₅ ⟶ o₃} {Le : o₅ ⟶ o₆}
    (Hn : nearby = E ≫ Ψe) (Hs : special = P ≫ Le) (h₁ : x ≫ E = P ≫ S)
    (h₂ : S ≫ Ψe = Le ≫ sp) : x ≫ nearby = special ≫ sp := by
  subst Hn Hs
  rw [Category.assoc, reassoc_of% h₁, h₂]

/-- A morphism equal to a composite of isomorphisms is an isomorphism. -/
private theorem isIso_of_eq_comp {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Z}
    {g : X ⟶ Y} {h : Y ⟶ Z} (e : f = g ≫ h) [IsIso g] [IsIso h] : IsIso f := by
  subst e
  infer_instance

end Abstract

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
  {κ₁ : B₁ →+* endStrictRing k} {κ₂ : B₂ →+* endStrictRing k} {Y₁ Y₂ : Scheme.{u}}
  (g₁ : Y₁ ⟶ Spec (.of B₁)) (g₂ : Y₂ ⟶ Spec (.of B₂))
  {a : strictChart κ₁ g₁ ⟶ strictChart κ₂ g₂} {a' : strictChartSpecial κ₁ g₁ ⟶ strictChartSpecial κ₂ g₂}

/-- The comparison of special restrictions along a square of special fibres is invertible. -/
private theorem isIso_specialInputComparison
    (sq : CommSq (traitNearbyModel κ₁ g₁).i a' a (traitNearbyModel κ₂ g₂).i)
    {K₀ : CoefficientDerivedCategory Λ (strictChart κ₂ g₂)}
    {K₁ : CoefficientDerivedCategory Λ (strictChart κ₁ g₁)}
    (e : (derivedPullback Λ a).obj K₀ ≅ K₁) : IsIso (specialInputComparison Λ sq e) := by
  unfold specialInputComparison
  exact IsIso.comp_isIso' inferInstance (Functor.map_isIso _ e.hom)

/-- The comparison of nearby cycles along a morphism of chart models with invertible pullback
exchange is invertible. -/
private theorem isIso_nearbyInputComparison
    (φ : (traitNearbyModel κ₁ g₁).Hom (traitNearbyModel κ₂ g₂) a a')
    [IsIso (φ.pullbackExchange Λ)]
    {K₀ : CoefficientDerivedCategory Λ (strictChart κ₂ g₂)}
    {K₁ : CoefficientDerivedCategory Λ (strictChart κ₁ g₁)}
    (e : (derivedPullback Λ a).obj K₀ ≅ K₁) : IsIso (nearbyInputComparison Λ φ e) := by
  unfold nearbyInputComparison
  infer_instance

set_option maxHeartbeats 200000 in
/-- The specialization square for a morphism `φ` of chart models over `a` and a square `sq` of
special fibres, with an identification `e : La^* K₀ ≅ K₁` of inputs, given the naturality of
`chartSpecialization` (`hnat`) and its compatibility with pullback exchanges (`hexch`). -/
private theorem chartSpecialization_inputComparison_square
    (hnat : ∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of A))
      (K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι g))
        Ab.{u + 1}) (condensedRingObj Λ (strictChart ι g)))) (e : K ⟶ K'),
      chartSpecialization Λ g K ≫ ((traitNearbyModel ι g).nearbyCycles Λ).map e =
        L(((traitNearbyModel ι g).i)^*⟦Λ⟧).map e ≫ chartSpecialization Λ g K')
    (hexch : ∀ (B₁ B₂ : Type u) [CommRing B₁] [CommRing B₂] (κ₁ : B₁ →+* endStrictRing k)
      (κ₂ : B₂ →+* endStrictRing k) (Y₁ Y₂ : Scheme.{u}) (g₁ : Y₁ ⟶ Spec (.of B₁))
      (g₂ : Y₂ ⟶ Spec (.of B₂)) (a : strictChart κ₁ g₁ ⟶ strictChart κ₂ g₂)
      (a' : strictChartSpecial κ₁ g₁ ⟶ strictChartSpecial κ₂ g₂)
      (φ : (traitNearbyModel κ₁ g₁).Hom (traitNearbyModel κ₂ g₂) a a') (_ : φ.total = a)
      (sq : CommSq (traitNearbyModel κ₁ g₁).i a' a (traitNearbyModel κ₂ g₂).i)
      (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
        (strictChart κ₂ g₂)) Ab.{u + 1}) (condensedRingObj Λ (strictChart κ₂ g₂)))),
      L((a')^*⟦Λ⟧).map (chartSpecialization Λ g₂ K) ≫ (φ.pullbackExchange Λ).app K =
        (pullbackSquareComparison Λ sq).hom.app K ≫
          chartSpecialization Λ g₁ (L((a)^*⟦Λ⟧).obj K))
    (φ : (traitNearbyModel κ₁ g₁).Hom (traitNearbyModel κ₂ g₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel κ₁ g₁).i a' a (traitNearbyModel κ₂ g₂).i)
    {K₀ : CoefficientDerivedCategory Λ (strictChart κ₂ g₂)}
    {K₁ : CoefficientDerivedCategory Λ (strictChart κ₁ g₁)}
    (e : (derivedPullback Λ a).obj K₀ ≅ K₁) :
    (derivedPullback Λ a').map (chartSpecialization Λ g₂ K₀) ≫ nearbyInputComparison Λ φ e =
      specialInputComparison Λ sq e ≫ chartSpecialization Λ g₁ K₁ :=
  specialization_square_chase (E := (φ.pullbackExchange Λ).app K₀)
    (Ψe := ((traitNearbyModel κ₁ g₁).nearbyCycles Λ).map e.hom)
    (P := (pullbackSquareComparison Λ sq).hom.app K₀)
    (Le := L(((traitNearbyModel κ₁ g₁).i)^*⟦Λ⟧).map e.hom) rfl rfl
    (hexch B₁ B₂ κ₁ κ₂ Y₁ Y₂ g₁ g₂ a a' φ hφ sq K₀)
    (hnat B₁ κ₁ Y₁ g₁ ((derivedPullback Λ a).obj K₀) K₁ e.hom)

end Generic

section Main

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁]
  (r : A₀ →+* A₁) {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀))
  (ι₀ : A₀ →+* endStrictRing k) (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : CoefficientDerivedCategory Λ X)

set_option hygiene false in
local notation "𝐜" => (strictChartBaseChangeIso r f ι₀ ι₁ h).hom
set_option hygiene false in
local notation "𝐛" => strictChartBaseChangeSpecial r f ι₀ ι₁ h
set_option hygiene false in
local notation "𝐟₁" => chartBaseChangeMap r f
set_option hygiene false in
local notation "𝛗" => strictChartBaseChangeModelHom r f ι₀ ι₁ h
set_option hygiene false in
local notation "𝚿₁" => (traitNearbyModel ι₁ (chartBaseChangeMap r f)).nearbyCycles Λ
set_option hygiene false in
local notation "𝐁₁" => chartBaseChangePullback r f Λ B
set_option hygiene false in
local notation "𝐊₀" => originalInput f ι₀ Λ B
set_option hygiene false in
local notation "𝐊₁" => extendedInput r f ι₁ Λ B
set_option hygiene false in
local notation "𝐞" => (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom
set_option hygiene false in
local notation "𝐢₁" =>
  pullback.fst (strictChartStructure ι₁ (chartBaseChangeMap r f)) (strictTraitSpecialPoint k)
set_option hygiene false in
local notation "𝐢₀" => pullback.fst (strictChartStructure ι₀ f) (strictTraitSpecialPoint k)

/-- The square of special fibres used by `strictChartBaseChangeSpecialRestriction`. -/
private theorem strictChartBaseChangeSpecialSquare : CommSq 𝐢₁ 𝐛 𝐜 𝐢₀ :=
  ⟨(pullback.lift_fst _ _ _).symm⟩

set_option hygiene false in
local notation "𝐬𝐪" => strictChartBaseChangeSpecialSquare r f ι₀ ι₁ h

set_option maxHeartbeats 200000 in
/-- The specialization statement for the strict chart base change, given the naturality of
`chartSpecialization` in the complex (`hnat`) and its compatibility with pullback exchanges of
morphisms of chart models (`hexch`). These hypotheses are the first clause and the first half of
the third clause of `NearbySpecializationNaturalityStatement`. -/
private theorem strictChartBaseChangeSpecialization_of_naturality
    (hnat : ∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of A))
      (K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι g))
        Ab.{u + 1}) (condensedRingObj Λ (strictChart ι g)))) (e : K ⟶ K'),
      chartSpecialization Λ g K ≫ ((traitNearbyModel ι g).nearbyCycles Λ).map e =
        L(((traitNearbyModel ι g).i)^*⟦Λ⟧).map e ≫ chartSpecialization Λ g K')
    (hexch : ∀ (B₁ B₂ : Type u) [CommRing B₁] [CommRing B₂] (κ₁ : B₁ →+* endStrictRing k)
      (κ₂ : B₂ →+* endStrictRing k) (Y₁ Y₂ : Scheme.{u}) (g₁ : Y₁ ⟶ Spec (.of B₁))
      (g₂ : Y₂ ⟶ Spec (.of B₂)) (a : strictChart κ₁ g₁ ⟶ strictChart κ₂ g₂)
      (a' : strictChartSpecial κ₁ g₁ ⟶ strictChartSpecial κ₂ g₂)
      (φ : (traitNearbyModel κ₁ g₁).Hom (traitNearbyModel κ₂ g₂) a a') (_ : φ.total = a)
      (sq : CommSq (traitNearbyModel κ₁ g₁).i a' a (traitNearbyModel κ₂ g₂).i)
      (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
        (strictChart κ₂ g₂)) Ab.{u + 1}) (condensedRingObj Λ (strictChart κ₂ g₂)))),
      L((a')^*⟦Λ⟧).map (chartSpecialization Λ g₂ K) ≫ (φ.pullbackExchange Λ).app K =
        (pullbackSquareComparison Λ sq).hom.app K ≫
          chartSpecialization Λ g₁ (L((a)^*⟦Λ⟧).obj K)) :
    StrictChartBaseChangeSpecializationStatement r f ι₀ ι₁ h Λ B := by
  have hb : IsIso 𝐛 := by
    unfold strictChartBaseChangeSpecial
    infer_instance
  have hsg : IsIso (strictChartBaseChangeStrictGeneric r f ι₀ ι₁ h) := by
    unfold strictChartBaseChangeStrictGeneric
    infer_instance
  have hg : IsIso (strictChartBaseChangeGeneric r f ι₀ ι₁ h) := by
    unfold strictChartBaseChangeGeneric
    infer_instance
  have htot : IsIso 𝛗.total := (inferInstance : IsIso 𝐜)
  have hgen : IsIso 𝛗.generic := hg
  have hx : IsIso (𝛗.pullbackExchange Λ) :=
    NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso Λ 𝛗
  have hs := isIso_specialInputComparison Λ 𝐟₁ f 𝐬𝐪 (K₀ := 𝐊₀) (K₁ := 𝐊₁)
    (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B)
  have hn := isIso_nearbyInputComparison Λ 𝐟₁ f 𝛗 (K₀ := 𝐊₀) (K₁ := 𝐊₁)
    (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B)
  have hsq := chartSpecialization_inputComparison_square Λ 𝐟₁ f hnat hexch 𝛗 rfl 𝐬𝐪
    (K₀ := 𝐊₀) (K₁ := 𝐊₁) (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B)
  unfold StrictChartBaseChangeSpecializationStatement
  exact ⟨hb, hsg, hg, hx, And.intro hs (And.intro hn hsq)⟩

set_option maxHeartbeats 200000 in
/-- **Specialization under the strict chart base change.** The maps of special fibres, of generic
fibres over `K^nr` and of geometric generic fibres are isomorphisms, the pullback exchange of the
comparison of nearby-cycles models is invertible, and the comparisons of special restrictions and
of nearby cycles are isomorphisms intertwining the two specialization maps. -/
theorem strictChartBaseChangeSpecialization_proof :
    StrictChartBaseChangeSpecializationStatement r f ι₀ ι₁ h Λ B :=
  strictChartBaseChangeSpecialization_of_naturality r f ι₀ ι₁ h Λ B
    (nearbySpecializationNaturality Λ k).1
    (fun B₁ B₂ _ _ κ₁ κ₂ Y₁ Y₂ g₁ g₂ a a' φ hφ sq =>
      ((nearbySpecializationNaturality Λ k).2.2.1 B₁ B₂ κ₁ κ₂ Y₁ Y₂ g₁ g₂ a a' φ hφ sq).1)

end Main

end Langlands.Henniart.Laumon
