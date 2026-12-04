import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel
import Langlands.Galois.Local.SeparableUnramifiedProof
import Mathlib.RingTheory.Localization.NormTrace

/-! # Descent of fixed Lie classes over the maximal unramified field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel nonZeroDivisors
open Langlands.GroupScheme Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Kᵤ" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

section Trace

variable (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]

private local instance spectralExtendsCanonical :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F E) where
  val_isEquiv_comap x y := by
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      spectralNorm F E (algebraMap F E x) ≤ spectralNorm F E (algebraMap F E y)
    simp only [spectralNorm_extends]
    exact (localNormedField_le F x y).symm

private local instance : Algebra ↥𝒪[F] (extensionIntegers F E) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F E)

private local instance : IsScalarTower ↥𝒪[F] (extensionIntegers F E) E :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F E)

private theorem exists_integral_field_trace_one (hE : ArithmeticUnramified F E) :
    ∃ a : extensionIntegers F E, Algebra.trace F E (a : E) = 1 := by
  obtain ⟨a, ha⟩ := BruhatTits.IntegralModels.UnramifiedNormOne.hasTraceOne F E hE
  let := BruhatTits.IntegralModels.UnramifiedNormOne.isLocalization F E
  refine ⟨a, ?_⟩
  have h := Algebra.trace_localization (R := ↥𝒪[F]) (Rₘ := F) (Sₘ := E)
    (nonZeroDivisors ↥𝒪[F]) a
  rw [ha, map_one] at h
  exact h

end Trace

variable (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "H" => baseChanged F Kᵤ G
local notation "VK" => GenericLie O H
set_option quotPrecheck false in
local notation "VF" => GenericLie ↥𝒪[F] G
set_option quotPrecheck false in
local notation "d" => GenericLie.baseChangeMap ↥𝒪[F] O Kᵤ G

private def coefficientEquiv : VK ≃ₗ[Kᵤ] Additive (lieKernel G Kᵤ) :=
  (GenericLie.equiv O H).trans (Lie.kernelBaseChangeLinearEquiv F Kᵤ G Kᵤ)

private theorem coefficientEquiv_baseChange (Y : VF) :
    coefficientEquiv G (d Y) =
      lieKernelMapLinear G (Algebra.ofId F Kᵤ) (GenericLie.equiv ↥𝒪[F] G Y) := by
  change (Lie.kernelBaseChangeLinearEquiv F Kᵤ G Kᵤ)
    ((Lie.kernelBaseChangeLinearEquiv F Kᵤ G Kᵤ).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

private theorem coefficientEquiv_conjugate (σ : Kᵤ ≃ₐ[F] Kᵤ) (X : VK) :
    coefficientEquiv G (genericLieGaloisConjugate G σ X) =
      lieKernelMapLinear G σ.toAlgHom (coefficientEquiv G X) := by
  change Lie.kernelBaseChangeLinearEquiv F Kᵤ G Kᵤ (GenericLie.equiv O H
    ((GenericLie.equiv O H).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (Lie.kernelBaseChangeLinearEquiv F Kᵤ G Kᵤ).apply_symm_apply _

/-- Coefficient conjugation fixes the scalar extension of an original Lie vector. -/
theorem genericLieGaloisConjugate_baseChangeMap (σ : Kᵤ ≃ₐ[F] Kᵤ) (Y : VF) :
    genericLieGaloisConjugate G σ (d Y) = d Y := by
  apply (coefficientEquiv G).injective
  rw [coefficientEquiv_conjugate, coefficientEquiv_baseChange, Lie.lieKernelMapLinear_base]

/-- A Lie vector fixed modulo an integral submodule is congruent to an original-field
vector. The integral trace-one weights preserve the submodule of differences. -/
theorem exists_baseChange_sub_mem_of_conjugate_sub_mem [LocallyOfFiniteType G.X.hom]
    (N : Submodule O VK) (X : VK)
    (hX : ∀ σ : Kᵤ ≃ₐ[F] Kᵤ, genericLieGaloisConjugate G σ X - X ∈ N) :
    ∃ Y : VF, d Y - X ∈ N := by
  classical
  let C := Lie.finiteCoordinates G
  let c := (coefficientEquiv G).trans (C.equiv (CommAlgCat.of F Kᵤ))
  let cF := (GenericLie.equiv ↥𝒪[F] G).trans (C.equiv (CommAlgCat.of F F))
  have hconj (σ : Kᵤ ≃ₐ[F] Kᵤ) (Z : VK) (j) :
      c (genericLieGaloisConjugate G σ Z) j = σ (c Z j) := by
    change C.equiv (CommAlgCat.of F Kᵤ) (coefficientEquiv G (genericLieGaloisConjugate G σ Z)) j = _
    rw [coefficientEquiv_conjugate]
    exact congrFun (C.naturality (CommAlgCat.ofHom σ.toAlgHom) (coefficientEquiv G Z)) j
  have hbase (Y : VF) (j) : c (d Y) j = algebraMap F Kᵤ (cF Y j) := by
    change C.equiv (CommAlgCat.of F Kᵤ) (coefficientEquiv G (d Y)) j = _
    rw [coefficientEquiv_baseChange]
    exact congrFun (C.naturality (CommAlgCat.ofHom (Algebra.ofId F Kᵤ)) (GenericLie.equiv ↥𝒪[F] G Y)) j
  obtain ⟨E, hfin, hgal, hE, hArith, hcoords⟩ := (separableUnramified F).2
    (Finset.univ.image (c X))
  let := hfin
  let := hgal
  let : Algebra E Kᵤ := (IntermediateField.inclusion hE).toAlgebra
  let : IsScalarTower F E Kᵤ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v (j) : E := ⟨c X j, hcoords _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hv (j) : algebraMap E Kᵤ (v j) = c X j := rfl
  obtain ⟨a, ha⟩ := exists_integral_field_trace_one E hArith
  let b (τ : E ≃ₐ[F] E) : O := (fixedFieldIntegersEquiv F).symm
    ⟨algebraMap E Kᵤ (τ (a : E)), by
      change spectralNorm F Kᵤ (algebraMap E Kᵤ (τ (a : E))) ≤ 1
      rw [← spectralNorm.eq_of_tower (τ (a : E)), ← spectralNorm_eq_of_equiv (K := F) τ]
      exact a.property⟩
  have hb (τ : E ≃ₐ[F] E) : algebraMap O Kᵤ (b τ) = algebraMap E Kᵤ (τ (a : E)) := rfl
  have hsum : ∑ τ, b τ = 1 := by
    apply IsFractionRing.injective O Kᵤ
    rw [map_sum, map_one]
    simp only [hb]
    rw [← map_sum, ← trace_eq_sum_automorphisms, ha, map_one, map_one]
  let Z : VK := ∑ τ, b τ • genericLieGaloisConjugate G (τ.liftNormal Kᵤ) X
  have hdiff : Z - X ∈ N := by
    have he : (∑ τ, b τ • X) = X := by rw [← Finset.sum_smul, hsum, one_smul]
    have hmem : (∑ τ, b τ • (genericLieGaloisConjugate G (τ.liftNormal Kᵤ) X - X)) ∈ N :=
      N.sum_mem fun τ _ => N.smul_mem (b τ) (hX (τ.liftNormal Kᵤ))
    simpa only [smul_sub, Finset.sum_sub_distrib, he] using hmem
  let Y : VF := cF.symm fun j => Algebra.trace F E ((a : E) * v j)
  have hY : d Y = Z := by
    apply c.injective
    funext j
    rw [hbase]
    change algebraMap F Kᵤ ((cF (cF.symm _)) j) = c (∑ τ, b τ •
      genericLieGaloisConjugate G (τ.liftNormal Kᵤ) X) j
    rw [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply]
    calc
      algebraMap F Kᵤ (Algebra.trace F E ((a : E) * v j)) =
          algebraMap E Kᵤ (algebraMap F E (Algebra.trace F E ((a : E) * v j))) :=
        IsScalarTower.algebraMap_apply F E Kᵤ _
      _ = ∑ τ : E ≃ₐ[F] E, algebraMap E Kᵤ (τ ((a : E) * v j)) := by
        rw [trace_eq_sum_automorphisms, map_sum]
      _ = ∑ τ, c (b τ • genericLieGaloisConjugate G (τ.liftNormal Kᵤ) X) j := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [GenericLie.smul_def O (baseChanged F Kᵤ G), LinearEquiv.map_smul,
          Pi.smul_apply, smul_eq_mul, hb, hconj, ← hv j, AlgEquiv.liftNormal_commutes,
          map_mul, map_mul]
  exact ⟨Y, by rwa [hY]⟩

local notation "VU" => GenericLie O (baseChanged F (UnramifiedClosure F) G)

/-- Trace descent expressed on the base-changed group used by the apartment lifts. -/
theorem exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified [LocallyOfFiniteType G.X.hom]
    (N : Submodule O VU) (X : VU)
    (hX : ∀ σ : Kᵤ ≃ₐ[F] Kᵤ, (genericLieGaloisConjugate G σ X : VU) - X ∈ N) :
    ∃ Y : VF, (d Y : VU) - X ∈ N :=
  exists_baseChange_sub_mem_of_conjugate_sub_mem G N X hX

end Langlands.Geometry.Building
