import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.Geometry.Building.KPMoyPrasadModelDescent
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.Geometry.FormalGroup.CompletedUnramifiedFrobenius
import Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice

/-! # Coefficient conjugation of the Moy–Prasad Lie lattices -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "H" => baseChanged F K G

private theorem baseChangeAffineHom :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange

private local instance galoisTransportBaseChangeAffine :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom :=
  baseChangeAffineHom G

/-- The additive map underlying the coefficient action on the generic Lie algebra. -/
def genericLieGaloisMap (σ : K ≃ₐ[F] K) : GenericLie O H →+ GenericLie O H :=
  let e := (GenericLie.equiv O H).toAddEquiv
  e.symm.toAddMonoidHom.comp
    ((Lie.baseChangeGaloisEquiv F K G σ).toAddEquiv.toAddMonoidHom.comp e.toAddMonoidHom)

@[simp] theorem genericLieGaloisMap_apply (σ : K ≃ₐ[F] K) (X : GenericLie O H) :
    genericLieGaloisMap G σ X = genericLieGaloisConjugate G σ X := rfl

local instance galoisTransportIntegerAlgebra : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance galoisTransportIntegerTower : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private theorem fixedFieldIntegerAlgAut_algebraMap (σ : K ≃ₐ[F] K) :
    (algebraMap O K).comp (fixedFieldIntegerAlgAut F σ).toRingHom =
      σ.toRingHom.comp (algebraMap O K) :=
  RingHom.ext fun a =>
    Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ a

/-- The Lie lattice of an unramified base change is stable under coefficient conjugation. -/
theorem genericLieGaloisConjugate_mem_baseChangeUnramified_lieLattice
    (M : IntegralModel ↥𝒪[F] F G) (σ : K ≃ₐ[F] K)
    {X : GenericLie O H} (hX : X ∈ M.baseChangeUnramified.lieLattice) :
    genericLieGaloisConjugate G σ X ∈ M.baseChangeUnramified.lieLattice := by
  obtain ⟨Y, rfl⟩ := hX
  exact ⟨M.coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) Y,
    M.lieMap_coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) σ
      (fixedFieldIntegerAlgAut_algebraMap σ) Y⟩

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {G} {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (L : t.ApartmentLift)

/-- Coefficient conjugation preserves the depth Lie lattice at every lifted apartment point. -/
theorem genericLieGaloisConjugate_mem_moyPrasadDepthLie (x : P.Apartment) (v : ℝ≥0)
    (σ : K ≃ₐ[F] K) {X : GenericLie O H}
    (hX : X ∈ L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v) :
    genericLieGaloisConjugate G σ X ∈
      L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v := by
  obtain ⟨M, hM, _, hp⟩ := L.exists_minimalCongruentMoyPrasadModel x v
  let N := L.buildingData.moyPrasadDepthModel L.centralizer_isTorus (L.e x) v
  have hl : L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
      M.baseChangeUnramified.lieLattice :=
    IntegralModel.lieLattice_eq_of_integralPoints_eq
      (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
      N.smooth (M.isSmooth_baseChange O K hM) (N.points_eq.trans hp.symm)
  rw [hl] at hX ⊢
  exact genericLieGaloisConjugate_mem_baseChangeUnramified_lieLattice G M σ hX

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
