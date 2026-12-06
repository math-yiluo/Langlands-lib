import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Shimura.Unitary.SignatureUnitaryCentralCoverRepresentations
import Mathlib.Topology.LocalAtTarget

/-!
# Admissibility across the scalar central cover
-/

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean Topology
open scoped Matrix

variable {n r : ℕ}

local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r

variable (K : Subgroup ↥(signatureUnitary n r))
  (hK : ∀ (z : Circle), signatureCircleScalar n r z ∈ K)

local notation "L" => Subgroup.comap (Subgroup.subtype (signatureDetOne n r)) K

/-- The scalar cover restricted to a subgroup containing the scalar circle. -/
def signatureUnitarySubgroupCover : Circle × L →* K :=
  ((signatureUnitaryCentralCover n r).comp
    ((MonoidHom.id Circle).prodMap (Subgroup.subtype L))).codRestrict K fun p =>
      K.mul_mem (hK p.1) p.2.property

include hK in
private theorem subgroupCover_snd_mem
    (p : {p : Circle × S // signatureUnitaryCentralCover n r p ∈ K}) :
    p.val.2 ∈ L := by
  have h := K.mul_mem (K.inv_mem (hK p.val.1)) p.property
  change p.val.2.val ∈ K
  change (signatureCircleScalar n r p.val.1)⁻¹ *
    (signatureCircleScalar n r p.val.1 * p.val.2.val) ∈ K at h
  rwa [inv_mul_cancel_left] at h

private def signatureUnitarySubgroupCoverDomain :
    Circle × L ≃ₜ {p : Circle × S // signatureUnitaryCentralCover n r p ∈ K} where
  toFun p := ⟨(p.1, p.2.val), (signatureUnitarySubgroupCover K hK p).property⟩
  invFun p := (p.val.1, ⟨p.val.2, subgroupCover_snd_mem K hK p⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (show p.2.val = p.2.val from rfl))
  right_inv p := Subtype.ext (show p.val = p.val from rfl)
  continuous_toFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem isOpenQuotientMap_signatureUnitarySubgroupCover (hn : 0 < n) :
    IsOpenQuotientMap (signatureUnitarySubgroupCover K hK) := by
  change IsOpenQuotientMap ((K : Set U).restrictPreimage
    (signatureUnitaryCentralCover n r) ∘ signatureUnitarySubgroupCoverDomain K hK)
  exact ((isOpenQuotientMap_signatureUnitaryCentralCover r hn).restrictPreimage (K : Set U)).comp
    (signatureUnitarySubgroupCoverDomain K hK).isOpenQuotientMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ↥(signatureUnitary n r) →* (V →L[ℂ] V))
  (c : Circle →* ℂ) (hc : Continuous c)
  (hscalar : ∀ (z : Circle) (v : V), π (signatureCircleScalar n r z) v = c z • v)

include hK hc hscalar

/-- For an action with a continuous scalar character, admissibility for a subgroup
containing the circle agrees with admissibility for its determinant-one part. -/
theorem isAdmissible_signatureDetOneRestrict_iff (hn : 0 < n) :
    Langlands.Archimedean.IsAdmissible (signatureDetOneRestrict π) L ↔
      Langlands.Archimedean.IsAdmissible π K := by
  let j : L →* K := ((signatureDetOne n r).subtype.comp (Subgroup.subtype L)).codRestrict K
    (fun s => s.property)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  constructor
  · intro h d τ hτ
    have hle : intertwiners π K d τ ≤
        intertwiners (signatureDetOneRestrict π) L d (τ.comp j) :=
      fun T hT s x => hT (j s) x
    let := h d (τ.comp j) (hτ.comp hj)
    exact Submodule.finiteDimensional_of_le hle
  · intro h d τ hτ
    let φ := signatureUnitarySubgroupCover K hK
    let ρ : Representation ℂ K V :=
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp K.subtype
    have hρ : IsAdmissibleGKModule ρ := h
    let τ' : Circle × L →* Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun p => c p.1 • τ p.2
        map_one' := by
          change c 1 • τ 1 = 1
          rw [map_one, map_one, one_smul]
        map_mul' := fun p q => by
          change c (p.1 * q.1) • τ (p.2 * q.2) = (c p.1 • τ p.2) * (c q.1 • τ q.2)
          rw [map_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
    let η : Representation ℂ (Circle × L) (Fin d → ℂ) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp τ'
    have hη (x : Fin d → ℂ) (ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ) :
        Continuous fun p => ℓ (η p x) := by
      change Continuous fun p : Circle × L => ℓ ((c p.1 • τ p.2) *ᵥ x)
      exact ℓ.continuous_of_finiteDimensional.comp
        (((hc.comp continuous_fst).smul (hτ.comp continuous_snd)).matrix_mulVec continuous_const)
    let := finiteDimensional_intertwiningMap_of_isQuotientMap φ
      (isOpenQuotientMap_signatureUnitarySubgroupCover K hK hn).isQuotientMap η ρ hη hρ
    let F : intertwiners (signatureDetOneRestrict π) L d τ →ₗ[ℂ] η.IntertwiningMap (ρ.comp φ) :=
      { toFun := fun T =>
          { toLinearMap := T.val
            isIntertwining' := fun p => LinearMap.ext fun x => by
              obtain ⟨z, s⟩ := p
              change T.val ((c z • τ s) *ᵥ x) =
                π (signatureUnitaryCentralCover n r (z, s.val)) (T.val x)
              rw [Matrix.smul_mulVec, map_smul, signatureUnitaryCentralCover_action_apply π hscalar]
              exact congrArg (c z • ·) (T.property s x) }
        map_add' := fun _ _ => Representation.IntertwiningMap.ext rfl
        map_smul' := fun _ _ => Representation.IntertwiningMap.ext rfl }
    exact Module.Finite.of_injective F fun A B hAB =>
      Subtype.ext (congrArg Representation.IntertwiningMap.toLinearMap hAB)

end Langlands.Shimura
