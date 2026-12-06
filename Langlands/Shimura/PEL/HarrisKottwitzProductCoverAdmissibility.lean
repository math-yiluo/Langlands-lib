import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Shimura.PEL.HarrisKottwitzProductCoverRepresentations
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Mathlib.Topology.LocalAtTarget

/-! # Admissibility across the Harris scalar cover -/

noncomputable section

open Langlands.Archimedean Topology
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

set_option quotPrecheck false in
local notation "G" => ↥(harrisArchimedeanInvolution n I d).unitary
local notation "S" => HarrisDetOneProduct n d

theorem harrisSignatureCircleScalar_mem_compact (z : I → Circle) :
    harrisSignatureCircleScalar n d z ∈ harrisUnitaryCompact n I d := by
  rw [harrisUnitaryCompact_eq]
  have h := congrArg (fun g : signatureUnitary n (harrisPositiveRank n d d) => g.val.val)
    (harrisSignatureCircleScalar_component n d z d)
  change (harrisSignatureCircleScalar n d z).val.val d =
    (signatureCircleScalar n (harrisPositiveRank n d d) (z d)).val.val at h
  change (harrisSignatureCircleScalar n d z).val.val d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * (harrisSignatureCircleScalar n d z).val.val d
  rw [h]
  exact congrArg Units.val (Matrix.GeneralLinearGroup.scalar_commute
    (Circle.toUnits (z d)) (signatureUnit n (n - 1)))

/-- The determinant-one part of the Harris compact subgroup. -/
def harrisDetOneProductCompact (n : ℕ) {I : Type*} [DecidableEq I] (d : I) :
    Subgroup (HarrisDetOneProduct n d) :=
  (harrisUnitaryCompact n I d).comap (harrisSignatureDetOneProductInclusion n d)

variable (K : Subgroup ↥(harrisArchimedeanInvolution n I d).unitary)
  (hK : ∀ (z : I → Circle), harrisSignatureCircleScalar n d z ∈ K)

local notation "L" => K.comap (harrisSignatureDetOneProductInclusion n d)

/-- The scalar cover restricted to a subgroup containing the scalar circles. -/
def harrisSignatureSubgroupCover : ((I → Circle) × L) →* K :=
  ((harrisSignatureCentralCover n d).comp
    ((MonoidHom.id (I → Circle)).prodMap (Subgroup.subtype L))).codRestrict K fun p => by
      change harrisSignatureCentralCover n d (p.1, p.2.val) ∈ K
      rw [harrisSignatureCentralCover_eq_mul]
      exact K.mul_mem (hK p.1) p.2.property

private def harrisSignatureSubgroupCoverDomain :
    ((I → Circle) × L) ≃ₜ
      {p : (I → Circle) × S // harrisSignatureCentralCover n d p ∈ K} where
  toFun p := ⟨(p.1, p.2.val), (harrisSignatureSubgroupCover K hK p).property⟩
  invFun p := (p.val.1, ⟨p.val.2, mem_harrisDetOneProduct_comap_of_cover_mem K hK p.property⟩)
  left_inv _ := Prod.ext rfl (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem isOpenQuotientMap_harrisSignatureSubgroupCover (hn : 0 < n) :
    IsOpenQuotientMap (harrisSignatureSubgroupCover K hK) := by
  change IsOpenQuotientMap ((K : Set G).restrictPreimage (harrisSignatureCentralCover n d) ∘
    harrisSignatureSubgroupCoverDomain K hK)
  exact ((isOpenQuotientMap_harrisSignatureCentralCover n d hn).restrictPreimage (K : Set G)).comp
    (harrisSignatureSubgroupCoverDomain K hK).isOpenQuotientMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ↥(harrisArchimedeanInvolution n I d).unitary →* (V →L[ℂ] V))
  (c : (I → Circle) →* ℂ) (hc : Continuous c)
  (hscalar : ∀ (z : I → Circle) (v : V), π (harrisSignatureCircleScalar n d z) v = c z • v)

include hK hc hscalar

/-- Admissibility for a subgroup containing the circles agrees with admissibility for its
determinant-one part. -/
theorem isAdmissible_harrisDetOneProductRestrict_iff (hn : 0 < n) :
    Langlands.Archimedean.IsAdmissible (harrisDetOneProductRestrict π) L ↔
      Langlands.Archimedean.IsAdmissible π K := by
  let j : L →* K := ((harrisSignatureDetOneProductInclusion n d).comp
    (Subgroup.subtype L)).codRestrict K fun s => s.property
  have hj : Continuous j :=
    ((continuous_harrisSignatureDetOneProductInclusion n d).comp continuous_subtype_val).subtype_mk _
  constructor
  · intro h k τ hτ
    have hle : intertwiners π K k τ ≤
        intertwiners (harrisDetOneProductRestrict π) L k (τ.comp j) :=
      fun T hT s x => hT (j s) x
    let := h k (τ.comp j) (hτ.comp hj)
    exact Submodule.finiteDimensional_of_le hle
  · intro h k τ hτ
    let φ := harrisSignatureSubgroupCover K hK
    let ρ : Representation ℂ K V :=
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp K.subtype
    have hρ : IsAdmissibleGKModule ρ := h
    let τ' : ((I → Circle) × L) →* Matrix (Fin k) (Fin k) ℂ :=
      { toFun := fun p => c p.1 • τ p.2
        map_one' := by
          change c 1 • τ 1 = 1
          rw [map_one, map_one, one_smul]
        map_mul' := fun p q => by
          change c (p.1 * q.1) • τ (p.2 * q.2) = (c p.1 • τ p.2) * (c q.1 • τ q.2)
          rw [map_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
    let η : Representation ℂ ((I → Circle) × L) (Fin k → ℂ) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp τ'
    have hη (x : Fin k → ℂ) (ℓ : (Fin k → ℂ) →ₗ[ℂ] ℂ) :
        Continuous fun p => ℓ (η p x) := by
      change Continuous fun p : (I → Circle) × L => ℓ ((c p.1 • τ p.2) *ᵥ x)
      exact ℓ.continuous_of_finiteDimensional.comp
        (((hc.comp continuous_fst).smul (hτ.comp continuous_snd)).matrix_mulVec continuous_const)
    let := finiteDimensional_intertwiningMap_of_isQuotientMap φ
      (isOpenQuotientMap_harrisSignatureSubgroupCover K hK hn).isQuotientMap η ρ hη hρ
    let F : intertwiners (harrisDetOneProductRestrict π) L k τ →ₗ[ℂ]
        η.IntertwiningMap (ρ.comp φ) :=
      { toFun := fun T =>
          { toLinearMap := T.val
            isIntertwining' := fun p => LinearMap.ext fun x => by
              obtain ⟨z, s⟩ := p
              change T.val ((c z • τ s) *ᵥ x) =
                π (harrisSignatureCentralCover n d (z, s.val)) (T.val x)
              rw [Matrix.smul_mulVec, map_smul, harrisSignatureCentralCover_action_apply π hscalar]
              exact congrArg (c z • ·) (T.property s x) }
        map_add' := fun _ _ => Representation.IntertwiningMap.ext rfl
        map_smul' := fun _ _ => Representation.IntertwiningMap.ext rfl }
    exact Module.Finite.of_injective F fun A B hAB =>
      Subtype.ext (congrArg Representation.IntertwiningMap.toLinearMap hAB)

end Langlands.Shimura.KottwitzReal
