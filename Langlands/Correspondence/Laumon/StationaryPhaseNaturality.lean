import Langlands.Correspondence.Laumon.StationaryPhase
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact

/-!
# Naturality of the Fourier stalk comparisons at infinity

The comparison is natural in the input complex. The constitutive squares are the naturality
squares of the base-change and composition maps and the counits of the derived adjunctions.
Functorial vanishing-cycles maps give the square for the passage from nearby to vanishing cycles.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 65000

private theorem naturalitySquare {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (a : F ⟶ G) {X Y : C} (m : X ⟶ Y) :
    CommSq (a.app X) (F.map m) (G.map m) (a.app Y) :=
  ⟨(a.naturality m).symm⟩

private theorem functorEqualitySquare {C D T : Type*} [Category C] [Category D]
    (F : T → C ⥤ D) {t t' : T} (h : t = t') {X Y : C} (m : X ⟶ Y) :
    CommSq (eqToHom (congrArg (fun t ↦ (F t).obj X) h)) ((F t).map m) ((F t').map m)
      (eqToHom (congrArg (fun t ↦ (F t).obj Y) h)) := by
  subst h
  exact ⟨by simp⟩

private theorem map_comp_comparison {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} {W : D} (u : X ⟶ Y) (v : Y ⟶ Z) (w : X ⟶ Z) (β : F.obj Z ⟶ W)
    (hw : u ≫ v = w) :
    F.map u ≫ F.map v ≫ β = F.map w ≫ β := by
  rw [← F.map_comp_assoc, hw]

section Triangle

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

local notation "𝒟" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab)
    (condensedRingObj Λ (strictChart ι f)))

private theorem chartNearbyToVanishing_commSq (S : VanishingCyclesMaps ι f) (hS : S.IsFunctorial)
    {B B' : 𝒟} (g : B ⟶ B') :
    CommSq (chartVanishingTriangle Λ f B).mor₂
      (((traitNearbyModel ι f).nearbyCycles Λ).map g) (S.map Λ g)
      (chartVanishingTriangle Λ f B').mor₂ := by
  obtain ⟨θ, -, h₂, h₃⟩ := hS.1 Λ g
  have h := θ.comm₂
  rw [h₂, h₃] at h
  refine ⟨?_⟩
  dsimp only [chartVanishingCycles]
  transport_exact h

end Triangle

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => Over.left (fourierLine k)
local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "f" => fourierTraitProjection p b
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "c" => infiniteFourierChartMap k
local notation "cₛ" => infiniteFourierChartSpecialMap k
local notation "t" => finiteFourierTargetPoint k
local notation "e" => strictChartStructure ι f₀
local notation "g₀" => fourierStrictTargetMap b
local notation "g₁" => fourierStrictSourceMap p b
local notation "q" => fourierStrictProjection p b
private abbrev strictFourierKernelMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc(A)⟦Λ⟧} (m : K ⟶ K') :=
  L((strictChartProjection ι f)^*⟦Λ⟧).map (infiniteFourierChartKernelMap ℓ ψ m)

private abbrev strictFourierTargetMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc(A)⟦Λ⟧} (m : K ⟶ K') :=
  L((strictChartProjection ι f₀)^*⟦Λ⟧).map (infiniteFourierTargetComplexMap ℓ ψ m)

private abbrev compactifiedTransformMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc(A)⟦Λ⟧} (m : K ⟶ K') :=
  (boundedConstructible _).ι.map ((compactifiedArithmeticFourier ℓ ψ).map m)

private def shiftedDirectImageComparison (ψ : AddChar k (PadicAlgCl ℓ)) :
    compactifiedArithmeticFourier ℓ ψ ⋙
        (boundedConstructible (condensedRingObj Λ (fourierDualCompletion k).left)).ι ⟶
      extendedFourierKernel k ℓ ψ ⋙ (boundedConstructible _).ι ⋙ shiftFunctor _ (1 : ℤ) ⋙ R((p)_*⟦Λ⟧) :=
  let H := extendedFourierKernel k ℓ ψ
  let P := boundedConstructibleLowerStarOfIsProper ℓ
    (Scheme.overProjectiveLineProj (fourierDualCompletion k))
  let J := (boundedConstructible (condensedRingObj Λ (fourierDualCompletion k).left)).ι
  let T := shiftFunctor (𝒟[(fourierDualCompletion k).left]) (1 : ℤ)
  Functor.whiskerLeft (H ⋙ P) (J.commShiftIso (1 : ℤ)).hom ≫
    Functor.whiskerLeft H (Functor.whiskerRight
      (boundedConstructibleLowerStarOfIsProperCompatibility ℓ
        (Scheme.overProjectiveLineProj (fourierDualCompletion k))).hom T) ≫
    Functor.whiskerLeft (H ⋙ (boundedConstructible _).ι)
      ((R((p)_*⟦Λ⟧)).commShiftIso (1 : ℤ)).inv

private def factoredTraitRestriction (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc(A)⟦Λ⟧) :=
  L((g₀)^*⟦Λ⟧).map ((shiftedDirectImageComparison ℓ ψ).app K) ≫
    (baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app (infiniteFourierShiftedKernel ℓ ψ K)

set_option maxHeartbeats 200000 in
private theorem infiniteFourierTraitRestrictionMap_eq_factoredTraitRestriction
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc(A)⟦Λ⟧) :
    infiniteFourierTraitRestrictionMap ℓ ψ K = factoredTraitRestriction ℓ ψ K := by
  simp only [infiniteFourierTraitRestrictionMap, factoredTraitRestriction]
  fo_apply map_comp_comparison using _, _, _, _, _, _
  simp only [shiftedDirectImageComparison, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  rw [← Category.assoc]
  rfl

variable (ψ : AddChar k (PadicAlgCl ℓ))
  {K K' : Dᵇc(Over.left (fourierLine k))⟦Profinite.padicAlgClRingObj ℓ⟧} (m : K ⟶ K')

set_option maxHeartbeats 200000 in
/-- The arithmetic trait restriction at infinity commutes with the maps induced by `m`. -/
theorem infiniteFourierTraitRestriction_commSq :
    CommSq (infiniteFourierTraitRestrictionMap ℓ ψ K)
      (L((g₀)^*⟦Λ⟧).map (compactifiedTransformMap ℓ ψ m))
      (R((q)_*⟦Λ⟧).map (L((g₁)^*⟦Λ⟧).map (infiniteFourierShiftedKernelMap ℓ ψ m)))
      (infiniteFourierTraitRestrictionMap ℓ ψ K') := by
  have s₁ := L((g₀)^*⟦Λ⟧).map_commSq (naturalitySquare (shiftedDirectImageComparison ℓ ψ) m)
  have s₂ := naturalitySquare (baseChangeMap Λ (fourierStrictRestrictionSquare p b))
    (infiniteFourierShiftedKernelMap ℓ ψ m)
  dsimp only [Functor.comp_map, Functor.comp_obj] at s₁ s₂
  simp only [infiniteFourierTraitRestrictionMap_eq_factoredTraitRestriction, factoredTraitRestriction]
  dsimp only [compactifiedTransformMap, compactifiedArithmeticFourier,
    infiniteFourierShiftedKernelMap, Functor.comp_map]
  transport_exact (s₁.horiz_comp s₂)

set_option maxHeartbeats 200000 in
/-- The induced map between the pullback of the compactified transform and the pushforward
of the chart kernel is natural on the strict identity chart. -/
theorem infiniteFourierTargetComparison_commSq :
    CommSq (infiniteFourierTargetComparison ℓ ψ K) ((strictFourierTargetMap ℓ ψ m))
      (R((c)_*⟦Λ⟧).map ((strictFourierKernelMap ℓ ψ m))) (infiniteFourierTargetComparison ℓ ψ K') := by
  have hc : q = c ≫ e :=
    (strictChartMap_structure ι (f₂ := f₀) f (Category.comp_id _)).symm
  have s₁ := naturalitySquare (leftDerivedUpperStarComp Λ (strictChartProjection ι f₀) b).inv
    (compactifiedTransformMap ℓ ψ m)
  have s₂ := naturalitySquare
    (leftDerivedUpperStarCompOfEq Λ (infiniteFourierTargetChart_comp k)).hom
    (compactifiedTransformMap ℓ ψ m)
  have s₃ := L((e)^*⟦Λ⟧).map_commSq (infiniteFourierTraitRestriction_commSq ℓ ψ m)
  have s₄ := L((e)^*⟦Λ⟧).map_commSq (functorEqualitySquare (fun h ↦ R((h)_*⟦Λ⟧)) hc
    (L((g₁)^*⟦Λ⟧).map (infiniteFourierShiftedKernelMap ℓ ψ m)))
  have s₅ := L((e)^*⟦Λ⟧).map_commSq (naturalitySquare (rightDerivedLowerStarComp Λ c e).inv
    (L((g₁)^*⟦Λ⟧).map (infiniteFourierShiftedKernelMap ℓ ψ m)))
  have s₆ := naturalitySquare (derivedUpperStarLowerStarAdjunction Λ e).counit
    (R((c)_*⟦Λ⟧).map (L((g₁)^*⟦Λ⟧).map (infiniteFourierShiftedKernelMap ℓ ψ m)))
  have s₇ := R((c)_*⟦Λ⟧).map_commSq (naturalitySquare
    (leftDerivedUpperStarComp Λ (strictChartProjection ι f) (pullback.fst p b)).hom
    (infiniteFourierShiftedKernelMap ℓ ψ m))
  dsimp only [Functor.comp_map, Functor.id_map] at s₁ s₂ s₅ s₆ s₇
  have h := (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp (s₄.horiz_comp
    (s₅.horiz_comp (s₆.horiz_comp s₇)))))).w
  refine ⟨?_⟩
  dsimp only [infiniteFourierTargetComparison, strictFourierTargetMap, strictFourierKernelMap,
    infiniteFourierTargetComplexMap, infiniteFourierChartKernelMap, Functor.comp_map]
  transport_exact h

set_option maxHeartbeats 200000 in
/-- Natural inputs induce a commuting square for the exchange from the nearby cycles on the
identity chart to the special-fibre pushforward of the kernel's vanishing cycles. -/
theorem infiniteFourierExchange_commSq (S : VanishingCyclesMaps ι f) (hS : S.IsFunctorial) :
    CommSq (infiniteFourierExchange ℓ ψ K)
      (((traitNearbyModel ι f₀).nearbyCycles Λ).map ((strictFourierTargetMap ℓ ψ m)))
      (R((cₛ)_*⟦Λ⟧).map (S.map Λ ((strictFourierKernelMap ℓ ψ m))))
      (infiniteFourierExchange ℓ ψ K') := by
  have s₁ := ((traitNearbyModel ι f₀).nearbyCycles Λ).map_commSq
    (infiniteFourierTargetComparison_commSq ℓ ψ m)
  have s₂ := naturalitySquare ((infiniteFourierChartModelMap k).pushforwardExchange Λ)
    ((strictFourierKernelMap ℓ ψ m))
  have s₃ := R((cₛ)_*⟦Λ⟧).map_commSq
    (chartNearbyToVanishing_commSq Λ f S hS (strictFourierKernelMap ℓ ψ m))
  dsimp only [Functor.comp_map] at s₂
  have h := (s₁.horiz_comp (s₂.horiz_comp s₃)).w
  refine ⟨?_⟩
  dsimp only [infiniteFourierExchange]
  transport_exact h

/-- Naturality at a geometric point of the strict special fibre. -/
def IsInfiniteFourierStalkRestrictionNatural (S : VanishingCyclesMaps ι f)
    (x : Spec (.of (strictResidueRing k)) ⟶ fourierChartSpecial p b) (hx : x ≫ cₛ = t) : Prop :=
  infiniteFourierStalkRestriction ℓ ψ K x hx ≫ L((x)^*⟦Λ⟧).map (S.map Λ (strictFourierKernelMap ℓ ψ m)) =
    L((t)^*⟦Λ⟧).map (((traitNearbyModel ι f₀).nearbyCycles Λ).map (strictFourierTargetMap ℓ ψ m)) ≫
      infiniteFourierStalkRestriction ℓ ψ K' x hx

set_option maxHeartbeats 200000 in
/-- The stalk restrictions of stationary phase commute with morphisms of inputs, using the
functorial maps of the vanishing-cycles triangle. -/
theorem infiniteFourierStalkRestriction_naturality (S : VanishingCyclesMaps ι f) (hS : S.IsFunctorial)
    (x : Spec (.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
    (hx : x ≫ cₛ = t) :
    IsInfiniteFourierStalkRestrictionNatural ℓ ψ m S x hx := by
  have s₁ := L((t)^*⟦Λ⟧).map_commSq (infiniteFourierExchange_commSq ℓ ψ m S hS)
  have s₂ := naturalitySquare (leftDerivedUpperStarCompOfEq Λ hx).hom
    (R((cₛ)_*⟦Λ⟧).map (S.map Λ (strictFourierKernelMap ℓ ψ m)))
  have s₃ := L((x)^*⟦Λ⟧).map_commSq
    (naturalitySquare (derivedUpperStarLowerStarAdjunction Λ cₛ).counit
      (S.map Λ (strictFourierKernelMap ℓ ψ m)))
  have h := (s₁.horiz_comp (s₂.horiz_comp s₃)).w
  dsimp only [IsInfiniteFourierStalkRestrictionNatural, infiniteFourierStalkRestriction,
    strictFourierKernelMap, strictFourierTargetMap, infiniteFourierTargetComplexMap,
    infiniteFourierChartKernelMap]
  transport_exact h

end Fourier

/-- The stationary-phase restrictions are natural for bounded constructible inputs
with a functorial choice of maps on the vanishing cycles. -/
def InfiniteFourierStalkRestrictionNaturalityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    let ι := endStrictRingHom k
    let p := infiniteFourierProjection k
    let b := infiniteFourierTargetTrait k
    let f := fourierTraitProjection p b
    ∀ (ψ : AddChar k (PadicAlgCl ℓ)) (S : VanishingCyclesMaps ι f), S.IsFunctorial →
      ∀ (K K' : Dᵇc((fourierLine k).left)⟦Λ⟧) (m : K ⟶ K')
        (x : Spec (CommRingCat.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
        (hx : x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k),
        IsInfiniteFourierStalkRestrictionNatural ℓ ψ m S x hx

theorem infiniteFourierStalkRestrictionNaturality :
    InfiniteFourierStalkRestrictionNaturalityStatement.{u} := by
  intro k _ _ ℓ _ _ Λ ι p b f ψ S hS K K' m x hx
  exact infiniteFourierStalkRestriction_naturality ℓ ψ m S hS x hx

end Langlands.Henniart.Laumon
