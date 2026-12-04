import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.DerivedPullbackGaloisCoherence
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.SixFunctors.NearbyCycles.PushforwardExchangeSquare

/-!
# Galois compatibility of pushforward exchange on strict charts

The maps of strict charts and of their fibres commute with the trait Galois maps. The square
formula for mates of nearby-cycles pullback exchanges then gives compatibility of the
pushforward exchange with these actions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 45000

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (m : X₁ ⟶ X₂) (hm : m ≫ f₂ = f₁) (σ : Gal(endGenericClosure k/endField k))
  (hσ : (strictRingGalois σ).comp ι = ι)

section Abstract

variable {C₁ C₂ S₁ S₂ : Type*} [Category C₁] [Category C₂] [Category S₁] [Category S₂]
  {Ψ₁ : C₁ ⥤ S₁} {Ψ₂ : C₂ ⥤ S₂} {Rc : C₁ ⥤ C₂} {Rcₛ : S₁ ⥤ S₂} {La : C₁ ⥤ C₁}
  {Ld : C₂ ⥤ C₂} {Laₛ : S₁ ⥤ S₁} {Ldₛ : S₂ ⥤ S₂}

/-- A square law of a pushforward exchange `χ` with pullback exchanges `α₁`, `α₂` and base
change maps `bc`, `bc'` persists after composing with a map `g : La P ⟶ P` on both sides. -/
theorem exchangeSquare_comp_action (χ : Rc ⋙ Ψ₂ ⟶ Ψ₁ ⋙ Rcₛ) (α₁ : Ψ₁ ⋙ Laₛ ⟶ La ⋙ Ψ₁)
    (α₂ : Ψ₂ ⋙ Ldₛ ⟶ Ld ⋙ Ψ₂) (bc : Rc ⋙ Ld ⟶ La ⋙ Rc) (bc' : Rcₛ ⋙ Ldₛ ⟶ Laₛ ⋙ Rcₛ)
    (P : C₁) (g : La.obj P ⟶ P)
    (h : Ldₛ.map (χ.app P) ≫ bc'.app (Ψ₁.obj P) ≫ Rcₛ.map (α₁.app P) =
      α₂.app (Rc.obj P) ≫ Ψ₂.map (bc.app P) ≫ χ.app (La.obj P)) :
    Ldₛ.map (χ.app P) ≫ bc'.app (Ψ₁.obj P) ≫ Rcₛ.map (α₁.app P ≫ Ψ₁.map g) =
      α₂.app (Rc.obj P) ≫ Ψ₂.map (bc.app P ≫ Rc.map g) ≫ χ.app P := by
  have hn : Ψ₂.map (Rc.map g) ≫ χ.app P = χ.app (La.obj P) ≫ Rcₛ.map (Ψ₁.map g) :=
    χ.naturality g
  simp only [Functor.map_comp, Category.assoc]
  rw [hn, reassoc_of% h]

end Abstract

section Square

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {Y Y' Y₁ Y₁' Z Z' Z₁ Z₁' : Scheme.{u}} {M : NearbyCyclesModel Y Y'}
  {M₁ : NearbyCyclesModel Y₁ Y₁'} {P : NearbyCyclesModel Z Z'} {P₁ : NearbyCyclesModel Z₁ Z₁'}
  {u₀ : Z ⟶ Y} {u₀' : Z' ⟶ Y'} {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'} {v : Z ⟶ Z₁} {v' : Z' ⟶ Z₁'}
  {e : Z₁ ⟶ Y₁} {e' : Z₁' ⟶ Y₁'}

set_option maxHeartbeats 200000 in
/-- The square law of the nearby-cycles pushforward and pullback exchanges for a commutative
square of morphisms of models, in the form obtained from
`NearbyCyclesModel.pushforwardExchange_square_aux`. -/
theorem pushforwardExchange_pullbackExchange_square (φ₀ : P.Hom M u₀ u₀')
    (φ : M.Hom M₁ g g') (φ' : P.Hom P₁ v v') (φ₁ : P₁.Hom M₁ e e')
    (htot : φ₀.total ≫ φ.total = φ'.total ≫ φ₁.total)
    (hgen : φ₀.generic ≫ φ.generic = φ'.generic ≫ φ₁.generic) (hb : u₀ ≫ g = v ≫ e)
    (hs : u₀' ≫ g' = v' ≫ e')
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    L((e')^*⟦Λ⟧).map ((φ.pushforwardExchange Λ).app B) ≫
        (baseChangeMap Λ ⟨hs⟩).app ((M.nearbyCycles Λ).obj B) ≫
        R((v')_*⟦Λ⟧).map ((φ₀.pullbackExchange Λ).app B) =
      (φ₁.pullbackExchange Λ).app (R((g)_*⟦Λ⟧).obj B) ≫
        (P₁.nearbyCycles Λ).map ((baseChangeMap Λ ⟨hb⟩).app B) ≫
        (φ'.pushforwardExchange Λ).app (L((u₀)^*⟦Λ⟧).obj B) := by
  have key := NearbyCyclesModel.pushforwardExchange_square_aux
    (derivedUpperStarLowerStarAdjunction Λ g) (derivedUpperStarLowerStarAdjunction Λ v)
    (derivedUpperStarLowerStarAdjunction Λ g') (derivedUpperStarLowerStarAdjunction Λ v')
    (φ₀.pullbackExchange Λ) (φ₁.pullbackExchange Λ) (φ.pullbackExchange Λ)
    (φ'.pullbackExchange Λ) (φ.pushforwardExchange Λ) (φ'.pushforwardExchange Λ)
    (φ.map_pushforwardExchange_app_comp_counit_app Λ)
    (φ'.map_pushforwardExchange_app_comp_counit_app Λ)
    (pullbackSquareComparison Λ ⟨hb⟩).hom (pullbackSquareComparison Λ ⟨hs⟩).hom
    (baseChangeMap Λ ⟨hb⟩) (baseChangeMap Λ ⟨hs⟩)
    (Adjunction.exchangeRight_app_comp_counit' _ _ _ _ rfl)
    (Adjunction.exchangeRight_app_comp_counit' _ _ _ _ rfl)
    (fun C ↦ NearbyCyclesModel.Hom.pullbackExchange_square Λ φ₀ φ φ' φ₁ htot hgen hb hs C) B
  transport_exact key

end Square

section Nearby

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "c" => strictChartMap ι m hm
local notation "cₛ" => strictChartSpecialMap ι m hm
local notation "a" => strictChartGalois f₁ σ hσ
local notation "d" => strictChartGalois f₂ σ hσ
local notation "aₛ" => strictChartSpecialGalois f₁ σ hσ
local notation "dₛ" => strictChartSpecialGalois f₂ σ hσ
local notation "M" => traitNearbyModel ι f₁
local notation "N" => traitNearbyModel ι f₂
local notation "τ" => traitNearbyModelMap ι m hm
local notation "α" => traitNearbyModelGalois f₁ σ hσ
local notation "δ" => traitNearbyModelGalois f₂ σ hσ
local notation "Ψ₁" => NearbyCyclesModel.nearbyCycles Λ M
local notation "Ψ₂" => NearbyCyclesModel.nearbyCycles Λ N
local notation "χ" => NearbyCyclesModel.Hom.pushforwardExchange Λ τ
local notation "α₁" => NearbyCyclesModel.Hom.pullbackExchange Λ α
local notation "α₂" => NearbyCyclesModel.Hom.pullbackExchange Λ δ
local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The square of strict charts for the arithmetic Galois maps. -/
theorem strictChartGaloisSquare : CommSq a c c d :=
  ⟨strictChartGalois_comp_strictChartMap ι m hm σ hσ⟩

set_option maxHeartbeats 200000 in
/-- The square law of the nearby-cycles pushforward exchange with the Galois pullback exchanges. -/
theorem strictChartPushforwardExchange_galois_square (B : 𝒟[strictChart ι f₁]) :
    L((dₛ)^*⟦Λ⟧).map ((χ).app B) ≫
      (baseChangeMap Λ (strictChartSpecialGaloisSquare ι m hm σ hσ)).app ((Ψ₁).obj B) ≫
      R((cₛ)_*⟦Λ⟧).map ((α₁).app B) =
    (α₂).app (R((c)_*⟦Λ⟧).obj B) ≫
      (Ψ₂).map ((baseChangeMap Λ (strictChartGaloisSquare ι m hm σ hσ)).app B) ≫
      (χ).app (L((a)^*⟦Λ⟧).obj B) := by
  fo_apply pushforwardExchange_pullbackExchange_square using _, _, _, _, _,
    (strictChartGalois_comp_strictChartMap ι m hm σ hσ),
    (traitNearbyGenericGalois_comp_traitNearbyGenericMap ι m hm σ hσ),
    (strictChartGalois_comp_strictChartMap ι m hm σ hσ),
    (strictChartSpecialGaloisSquare ι m hm σ hσ).w, _

/-- The arithmetic Galois map on the strict pushforward of a complex pulled back to a chart. -/
def strictChartDirectImageGalois (B : 𝒟[X₁]) :
    L((d)^*⟦Λ⟧).obj (R((c)_*⟦Λ⟧).obj (strictChartPullback Λ ι f₁ B)) ⟶
      R((c)_*⟦Λ⟧).obj (strictChartPullback Λ ι f₁ B) :=
  (baseChangeMap Λ (strictChartGaloisSquare ι m hm σ hσ)).app _ ≫
    R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)

set_option maxHeartbeats 200000 in
/-- Pushforward exchange intertwines the nearby-cycles actions formed from the arithmetic
Galois map on the strict kernel and its direct image. -/
theorem strictChartPushforwardExchange_comp_nearbyCyclesAction (B : 𝒟[X₁]) :
    L((dₛ)^*⟦Λ⟧).map ((χ).app (strictChartPullback Λ ι f₁ B)) ≫
      (baseChangeMap Λ (strictChartSpecialGaloisSquare ι m hm σ hσ)).app
        (chartNearbyCycles Λ ι f₁ B) ≫
      R((cₛ)_*⟦Λ⟧).map (nearbyCyclesAction Λ f₁ B σ hσ) =
    (α₂).app (R((c)_*⟦Λ⟧).obj (strictChartPullback Λ ι f₁ B)) ≫
      (Ψ₂).map (strictChartDirectImageGalois ι m hm σ hσ Λ B) ≫
      (χ).app (strictChartPullback Λ ι f₁ B) := by
  unfold nearbyCyclesAction strictChartDirectImageGalois
  fo_apply exchangeSquare_comp_action using _, _, _, _, _, _, _,
    (strictChartPushforwardExchange_galois_square ι m hm σ hσ Λ (strictChartPullback Λ ι f₁ B))

end Nearby

end Langlands.Henniart.Laumon
