import Langlands.Endoscopy.Weighted.UnramifiedStage
import Langlands.Endoscopy.Weighted.RegularParameter
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Unramified extensions containing a given finite quotient field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
open LocalGalois.Separable

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    (Q : UnramifiedStage F) (π : UnramifiedQuotient F Γ)

local notation "Ω" => SeparableClosure F

/-- The finite unramified extension contains the field cut out by the quotient. -/
def Covers : Prop := IntermediateField.fixedField π.proj.ker ≤ Q.K

private theorem fixing_kernel :
    (IntermediateField.fixedField π.proj.ker).fixingSubgroup = π.proj.ker := by
  let H : ClosedSubgroup Gal(Ω/F) := ⟨π.proj.ker, π.proj.ker.isClosed_of_isOpen π.open_ker⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

theorem exists_covering (m : ℕ) (hm : 0 < m) :
    ∃ Q : UnramifiedStage F, Q.Covers π ∧ m ∣ Module.finrank F Q.K := by
  let E := IntermediateField.fixedField π.proj.ker
  have he : E.fixingSubgroup = π.proj.ker := fixing_kernel π
  have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (he ▸ π.open_ker)
  have : IsGalois F E := IsGalois.of_fixedField_normal_subgroup π.proj.ker
  have hi : E ≤ inertiaFixedField F := by
    intro x hx
    exact (mem_inertiaFixedField_iff F x).mpr fun σ hσ =>
      (IntermediateField.mem_fixedField_iff _ _).mp hx σ (π.inertia hσ)
  let B := ofDegree F m hm
  have hu := (finiteUnramifiedMaximality F (E ⊔ B.K)).mp (sup_le hi B.le_inertia)
  refine ⟨⟨E ⊔ B.K, hu⟩, le_sup_left, ?_⟩
  have hB : Module.finrank F B.K = m := finrank_ofDegree F m hm
  exact hB ▸ IntermediateField.finrank_dvd_of_le_right (show B.K ≤ E ⊔ B.K from le_sup_right)

/-- Lift of the finite arithmetic Frobenius to the separable closure. -/
def frobeniusLift : Gal(Ω/F) := Q.frobenius.liftNormal Ω

theorem restrict_frobeniusLift : Q.frobeniusLift.restrictNormal Q.K = Q.frobenius :=
  AlgEquiv.restrict_liftNormal _ _

variable {Q π}

theorem Covers.proj_eq (h : Q.Covers π) {τ σ : Gal(Ω/F)}
    (he : τ.restrictNormal Q.K = σ.restrictNormal Q.K) : π.proj τ = π.proj σ := by
  rw [MonoidHom.eq_iff, ← fixing_kernel, IntermediateField.mem_fixingSubgroup_iff]
  have hh : (σ⁻¹ * τ).restrictNormal Q.K = 1 := by
    change (AlgEquiv.restrictNormalHom Q.K) (σ⁻¹ * τ) = 1
    rw [map_mul, map_inv]
    change (σ.restrictNormal Q.K)⁻¹ * τ.restrictNormal Q.K = 1
    rw [he, inv_mul_cancel]
  intro x hx
  exact (AlgEquiv.restrictNormal_eq_one_iff Q.K _).mp hh x (h hx)

/-- A common nonnegative Frobenius exponent works on the entire extension and
on the given finite quotient. -/
theorem Covers.powers (h : Q.Covers π) (τ : Gal(Ω/F)) :
    ∃ m : ℕ, π.proj τ = π.proj Q.frobeniusLift ^ m ∧
      ∀ x : Q.K, τ (x : Ω) = (Q.frobeniusLift ^ m) (x : Ω) := by
  obtain ⟨m, hm⟩ := show τ.restrictNormal Q.K ∈ Submonoid.powers Q.frobenius from
    mem_powers_iff_mem_zpowers.mpr (Q.generates _)
  have he : τ.restrictNormal Q.K = (Q.frobeniusLift ^ m).restrictNormal Q.K := by
    change _ = (AlgEquiv.restrictNormalHom Q.K) (Q.frobeniusLift ^ m)
    rw [map_pow]
    change _ = Q.frobeniusLift.restrictNormal Q.K ^ m
    rw [restrict_frobeniusLift]
    exact hm.symm
  refine ⟨m, by rw [← map_pow]; exact h.proj_eq he, fun x => ?_⟩
  rw [← AlgEquiv.restrictNormal_apply Q.K, he, AlgEquiv.restrictNormal_apply]

end Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
