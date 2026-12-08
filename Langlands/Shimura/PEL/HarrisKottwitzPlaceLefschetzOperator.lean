import Langlands.Geometry.EtaleFrobeniusGlobalPasting
import Langlands.Shimura.PEL.HarrisKottwitzClosedFibreMaps
import Langlands.Shimura.PEL.HarrisKottwitzTraceSpecialization

/-! # The global correspondence operator of a place model -/

noncomputable section

universe u wX wY wR

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
  _root_.CategoryTheory.Limits
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Geometry Langlands.Shimura.Coefficients
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleTorsorTrace
  EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "I[" f "]" => inverseImage f R
local notation "t₀" => Spec.map (CommRingCat.ofHom (residue O))

variable (fX : X ⟶ Spec (.of O)) {Γ : Type u} [Group Γ] [Fintype Γ]
variable (Q : Action X.Etale Γ) (hQ : IsFiniteGeometricTorsor X Q)
variable (fY : Q.V.left ⟶ Spec (.of O)) (h₁ : proj Q ≫ fX = fY)
variable (b : Q.V.left ⟶ X) (h₂ : b ≫ fX = fY)
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R} {M : ℕᵒᵖ ⥤ ModuleSheaf Q.V.left R}
variable (a : L ⋙ I[b] ⟶ M) (d : M ⟶ L ⋙ I[proj Q])

local notation "Xg" => placeGeometricSpecialFibre v fX
local notation "Yg" => placeGeometricSpecialFibre v fY
local notation "P" => placeSpecialAction v fX Q fY h₁
local notation "hP" => placeSpecialAction_isFiniteGeometricTorsor v fX Q fY h₁ hQ
local notation "p₀" => pullback.fst fX t₀
local notation "q₀" => pullback.fst fY t₀
local notation "pr" => placeGeometricSpecialToClosedFibre v fX
local notation "prC" => placeGeometricSpecialToClosedFibre v fY
local notation "p" => placeGeometricSpecialProjection v fX
local notation "q" => placeGeometricSpecialProjection v fY
local notation "b₀" => placeClosedFibreMap v fX fY b h₂
local notation "a₀" => placeClosedFibreMap v fX fY (proj Q) h₁
local notation "bg" => placeGeometricSpecialFibreMap v fX fY b h₂
local notation "res[" j "]" => placeGeometricSpecialMap v fX (geometricFrobeniusLift v ^ j)
local notation "hc₁" => placeClosedFibreMap_fst v fX fY (proj Q) h₁
local notation "hc₂" => placeClosedFibreMap_fst v fX fY b h₂
local notation "hg₁" => placeGeometricSpecialFibreMap_closed v fX fY (proj Q) h₁
local notation "hg₂" => placeGeometricSpecialFibreMap_closed v fX fY b h₂
local notation "hp₁" => placeGeometricSpecialFibreMap_over v fX fY (proj Q) h₁
local notation "hp₂" => placeGeometricSpecialFibreMap_over v fX fY b h₂
local notation "hr[" j "]" => placeGeometricSpecialMap_closed v fX (geometricFrobeniusLift v ^ j)
local notation "hs[" j "]" => placeGeometricSpecialMap_over v fX (geometricFrobeniusLift v ^ j)

/-- The correspondence coefficient map on the closed fibre, obtained by composing
the forward and reverse maps of model coefficient diagrams and restricting to
the closed fibre. -/
def placeClosedCorrespondenceCoefficient :
    (L ⋙ I[p₀]) ⋙ I[b₀] ⟶ (L ⋙ I[p₀]) ⋙ I[a₀] :=
  correspondenceCoefficient hc₁ hc₂ (a ≫ d)

variable [HasDerivedCategory.{wX} (ModuleSheaf Xg R)]
variable [HasDerivedCategory.{wY} (ModuleSheaf Yg R)]
variable [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The global operator using coefficients on the closed fibre is intertwined
with the global operator computed by direct geometric restriction from the place model. -/
theorem placeClosedCorrespondence_globalOperator (i j : ℕ) :
    let e := Functor.associator L I[p₀] I[pr] ≪≫
      Functor.isoWhiskerLeft L
        (projectionInverseImageIso R p₀ p pr (placeGeometricSpecialToClosedFibre_fst v fX))
    globalOperator P hP i (projectionCoefficient (L ⋙ I[p₀]) hr[j])
        (correspondenceCoefficient hg₁ hg₂ (placeClosedCorrespondenceCoefficient v fX Q fY h₁ b h₂ a d)) ≫
      Functor.whiskerRight e.hom (cohomology Xg R i) =
    Functor.whiskerRight e.hom (cohomology Xg R i) ≫
      globalOperator P hP i (projectionCoefficient L hs[j])
        (correspondenceCoefficient hp₁ hp₂ (a ≫ d)) :=
  globalOperator_paste P hP (placeGeometricSpecialToClosedFibre_fst v fX)
    (placeGeometricSpecialToClosedFibre_fst v fY) hc₁ hc₂ hg₁ hg₂ hp₁ hp₂ hr[j] hs[j] (a ≫ d) i

omit [HasDerivedCategory.{wR} (ModuleCat.{u} R)] in
private theorem inverseImageSquare_app_eq {Z W Z' W' : Scheme.{u}}
    (r : Z' ⟶ Z) (s : W' ⟶ W) (f : W ⟶ Z) (g : W' ⟶ Z') (h : g ≫ r = s ≫ f)
    (E : ModuleSheaf Z R) :
    (inverseImageSquare R r f g s h).app E = squareInverseImageIso R r s f g h.symm E := by
  apply Iso.ext
  simp only [inverseImageSquare, squareInverseImageIso, projectionInverseImageIso, Iso.trans_hom,
    NatTrans.comp_app, inverseImageCongr_refl, Iso.trans_refl, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Iso.trans_inv, inverseImageCongr_inv_app, Category.assoc]

/-- The direct restriction of the global operator uses the special-fibre Frobenius,
the mixed cohomology pullback, and the torsor trace with the reverse coefficient map. -/
theorem placeModelCorrespondence_globalOperator_app (i j : ℕ) (k : ℕᵒᵖ) :
    (globalOperator P hP i (projectionCoefficient L hs[j])
      (correspondenceCoefficient hp₁ hp₂ (a ≫ d))).app k =
    (placeGeometricSpecialFrobeniusNatTrans v fX L i j).app k ≫
      modelMixedPullback (a.app k) i bg hp₂ ≫
      stageTrace P R hP i rfl (I[p].obj (L.obj k))
        (squareReverse Q P R (placeSpecialAction_square v fX Q fY h₁) (d.app k)) := by
  let a' : (L ⋙ I[p]) ⋙ I[bg] ⟶ M ⋙ I[q] :=
    Functor.whiskerLeft L (inverseImageSquare R p b bg q hp₂).hom ≫ Functor.whiskerRight a I[q]
  let d' : M ⋙ I[q] ⟶ (L ⋙ I[p]) ⋙ I[proj P] :=
    Functor.whiskerRight d I[q] ≫
      Functor.whiskerLeft L (inverseImageSquare R p (proj Q) (proj P) q hp₁).inv
  have hv : correspondenceCoefficient hp₁ hp₂ (a ≫ d) = a' ≫ d' := by
    simp only [correspondenceCoefficient, a', d', Functor.whiskerRight_comp, Category.assoc]
    rfl
  rw [hv, globalOperator_factor_app]
  have hφ : cohomologyPullbackWithCoefficients res[j] R i
        ((projectionCoefficient L hs[j]).app k) =
      (placeGeometricSpecialFrobeniusNatTrans v fX L i j).app k := by
    simp only [projectionCoefficient, NatTrans.comp_app, associator_hom_app,
      Functor.whiskerLeft_app, Category.id_comp]
    exact modelCohomologyPullback_geometricFrobenius v fX (L.obj k) i j
  rw [hφ, modelMixedPullback_eq]
  simp only [a', d', NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    squareReverse, ← Iso.app_inv, ← Iso.app_hom, inverseImageSquare_app_eq,
    squareInverseImageIso_hom]
  rfl

end Langlands.Shimura.PEL.HarrisKottwitz
