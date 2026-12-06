import Langlands.Shimura.PEL.HarrisKottwitzLevelFrobenius

/-! # Naturality of specialization at a finite place in the model coefficients -/

noncomputable section

universe u vJ w wX wY wZ wW wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain IsLocalRing Langlands.Global Langlands.Shimura.DecompositionGroupAction
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Pullback

variable {M X Y : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {F G : ModuleSheaf M R} (a : F ⟶ G) (n : ℕ)
  {p : X ⟶ M} {q : Y ⟶ M} (i : Y ⟶ X) (hi : i ≫ p = q)

/-- Pullbacks of cohomology with model coefficients are natural in the sheaf
on the model. -/
@[reassoc]
theorem modelCohomologyPullback_naturality :
    (cohomology X R n).map ((inverseImage p R).map a) ≫ modelCohomologyPullback G n i hi =
      modelCohomologyPullback F n i hi ≫ (cohomology Y R n).map ((inverseImage q R).map a) := by
  let e := (projectionInverseImageIso R p q i hi).hom
  have h := e.naturality a
  change (inverseImage i R).map ((inverseImage p R).map a) ≫ e.app G =
    e.app F ≫ (inverseImage q R).map a at h
  unfold modelCohomologyPullback cohomologyPullbackWithCoefficients
  rw [cohomologyPullback_naturality_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun t => (cohomologyPullback i R n).app ((inverseImage p R).obj F) ≫
    (cohomology Y R n).map t) h

end Pullback

private lemma comparison_naturality {C : Type*} [Category* C]
    {A B C₀ D A' B' C₀' D' : C}
    {e₁ : A ≅ B} {e₂ : C₀ ≅ B} {e₃ : C₀ ≅ D}
    {e₁' : A' ≅ B'} {e₂' : C₀' ≅ B'} {e₃' : C₀' ≅ D'}
    {a : A ⟶ A'} (b : B ⟶ B') (c : C₀ ⟶ C₀') {d : D ⟶ D'}
    (h₁ : a ≫ e₁'.hom = e₁.hom ≫ b)
    (h₂ : c ≫ e₂'.hom = e₂.hom ≫ b)
    (h₃ : c ≫ e₃'.hom = e₃.hom ≫ d) :
    a ≫ (e₁' ≪≫ e₂'.symm ≪≫ e₃').hom = (e₁ ≪≫ e₂.symm ≪≫ e₃).hom ≫ d := by
  have h₂' : b ≫ e₂'.inv = e₂.inv ≫ c := by
    apply (cancel_mono e₂'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h₂,
      Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂', h₃]

section Place

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
  {X Xbar : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
  [Smooth f] [IsProper f] {pbar : Xbar ⟶ X} {sbar : Xbar ⟶ Spec (.of (AlgebraicClosure F))}
  (sq : IsPullback pbar sbar f (placeGeometricGenericPoint v))
  {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wY} (ModuleSheaf (placeStrictModel v f) R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf (placeCompletedGenericFibre v f) R)]
  [HasDerivedCategory.{wW} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => localClosureIntegers v
local notation "tA" => Spec.map (CommRingCat.ofHom (valuationSubringToLocalClosureIntegers v))
local notation "tη" => Spec.map (CommRingCat.ofHom (ValuationSubring.subtype A))
local notation "pA" => pullback.fst f tA
local notation "πη" => pullback.snd f tA
local notation "iη" => pullback.fst πη tη
local notation "pS" => placeGeometricSpecialProjection v f
local notation "Xη" => placeCompletedGenericFibre v f
local notation "XA" => placeStrictModel v f
local notation "Xs" => placeGeometricSpecialFibre v f

variable {G H : ModuleSheaf X R} (a : G ⟶ H) {N N' : ℕ}
  (hN₀ : N ≠ 0) (hN'₀ : N' ≠ 0) (hNO : IsUnit (N : O)) (hN'O : IsUnit (N' : O))
  (hG : IsFiniteLocallyConstantEtaleSheaf G) (hH : IsFiniteLocallyConstantEtaleSheaf H)
  (hN : N • 𝟙 G = 0) (hN' : N' • 𝟙 H = 0) (n : ℕ)

/-- The comparison from the global geometric generic fibre to the special
fibre commutes with morphisms of model coefficients. -/
theorem placeGeometricSpecializationIso_naturality :
    (cohomology Xbar R n).map ((inverseImage pbar R).map a) ≫
        (placeGeometricSpecializationIso v f sq H hN'₀ hN'O hH hN' n).hom =
      (placeGeometricSpecializationIso v f sq G hN₀ hNO hG hN n).hom ≫
        (cohomology Xs R n).map ((inverseImage pS R).map a) := by
  unfold placeGeometricSpecializationIso
  apply comparison_naturality
    ((cohomology Xη R n).map ((inverseImage (iη ≫ pA) R).map a))
    ((cohomology XA R n).map ((inverseImage pA R).map a))
  · exact modelCohomologyPullback_naturality a n _ _
  · exact modelCohomologyPullback_naturality a n _ _
  · exact modelCohomologyPullback_naturality a n _ _

variable {J : Type vJ} [Category.{w} J]
  (T : J ⥤ ModuleSheaf X R) (N₀ : J → ℕ)
  (h₀ : ∀ r, N₀ r ≠ 0) (hO : ∀ r, IsUnit (N₀ r : O))
  (hT : ∀ r, IsFiniteLocallyConstantEtaleSheaf (T.obj r))
  (hAnn : ∀ r, N₀ r • 𝟙 (T.obj r) = 0)

/-- Smooth proper specialization at a place identifies the global geometric
generic and special fibre cohomology diagrams for a diagram of finite locally
constant model sheaves, each killed by a nonzero natural number that is a unit
in the valuation ring. -/
def placeGeometricSpecializationNatIso (n : ℕ) :
    T ⋙ inverseImage pbar R ⋙ cohomology Xbar R n ≅
      T ⋙ inverseImage pS R ⋙ cohomology Xs R n :=
  NatIso.ofComponents
    (fun r => placeGeometricSpecializationIso v f sq (T.obj r) (h₀ r) (hO r) (hT r) (hAnn r) n)
    (fun g => placeGeometricSpecializationIso_naturality v f sq (T.map g)
      (h₀ _) (h₀ _) (hO _) (hO _) (hT _) (hT _) (hAnn _) (hAnn _) n)

end Place

section Frobenius

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
  {R : Type u} [CommRing R]
  [HasDerivedCategory.{wW} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {J : Type vJ} [Category.{w} J] (T : J ⥤ ModuleSheaf X R)

local notation "Hs" n:max =>
  T ⋙ inverseImage (placeGeometricSpecialProjection v f) R ⋙
    cohomology (placeGeometricSpecialFibre v f) R n

/-- The closed-fibre Frobenius pullbacks act on the cohomology diagram
of a diagram of model coefficients. -/
def placeGeometricSpecialFrobeniusNatTrans (n j : ℕ) : Hs n ⟶ Hs n where
  app r := placeGeometricSpecialFrobeniusOperator v f (T.obj r) n j
  naturality {r r'} a := by
    change (cohomology (placeGeometricSpecialFibre v f) R n).map
          ((inverseImage (placeGeometricSpecialProjection v f) R).map (T.map a)) ≫
        placeGeometricSpecialFrobeniusOperator v f (T.obj r') n j =
      placeGeometricSpecialFrobeniusOperator v f (T.obj r) n j ≫
        (cohomology (placeGeometricSpecialFibre v f) R n).map
          ((inverseImage (placeGeometricSpecialProjection v f) R).map (T.map a))
    unfold placeGeometricSpecialFrobeniusOperator
    rw [← modelCohomologyPullback_geometricFrobenius, ← modelCohomologyPullback_geometricFrobenius]
    exact modelCohomologyPullback_naturality (T.map a) n _
      (placeGeometricSpecialMap_over v f (Langlands.GaloisRepresentation.geometricFrobeniusLift v ^ j))

end Frobenius

end Langlands.Shimura.PEL.HarrisKottwitz
