import Langlands.AbelianScheme.ComplexRiemannStatement
import Langlands.AbelianScheme.ComplexCoordinateDifferential
import Langlands.AbelianScheme.Tate.FieldRationalFaithfulnessProof

/-! # Rational full faithfulness of the complex period realization -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme.ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {A B C : AbelianScheme ComplexBase}

/-- The differential extends linearly to the actual rational Hom group. -/
def rationalCoordinateDifferential : Hom0 A B →ₗ[ℚ]
    ((Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ)) :=
  ({ toFun := u.coordinateDifferential
     map_zero' := u.coordinateDifferential_zero
     map_add' := u.coordinateDifferential_add } :
    (A ⟶ B) →+ _).toIntLinearMap.liftBaseChange ℚ

@[simp] theorem rationalCoordinateDifferential_tmul (q : ℚ) (f : A ⟶ B) :
    u.rationalCoordinateDifferential (q ⊗ₜ[ℤ] f) = q • u.coordinateDifferential f := rfl

theorem rationalCoordinateDifferential_injective (hR : ComplexTorusFullFaithfulnessStatement) :
    Function.Injective (u.rationalCoordinateDifferential (A := A) (B := B)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  obtain ⟨m, hm, f, hf⟩ := Tate.exists_nsmul_eq_one_tmul r
  have h := congrArg (u.rationalCoordinateDifferential (A := A) (B := B)) hf
  rw [map_nsmul, hr, smul_zero, rationalCoordinateDifferential_tmul, one_smul] at h
  obtain ⟨g, hg, hu⟩ := hR u A B 0 (fun _ _ => by simp)
  have hf0 : f = 0 := (hu f h.symm).trans (hu 0 u.coordinateDifferential_zero).symm
  rw [hf0, TensorProduct.tmul_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hf
  exact (smul_eq_zero.mp hf).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Rational periods inside the actual Lie coordinates. -/
def rationalPeriodInclusion (A : AbelianScheme ComplexBase) :
    ℚ ⊗[ℤ] (u.obj A).periodLattice →ₗ[ℚ] (Fin (u.obj A).dimension → ℂ) :=
  (u.obj A).periodLattice.subtype.liftBaseChange ℚ

@[simp] theorem rationalPeriodInclusion_tmul (A : AbelianScheme ComplexBase)
    (q : ℚ) (x : (u.obj A).periodLattice) :
    u.rationalPeriodInclusion A (q ⊗ₜ[ℤ] x) = q • (x : Fin (u.obj A).dimension → ℂ) := rfl

theorem rationalPeriodInclusion_injective (A : AbelianScheme ComplexBase) :
    Function.Injective (u.rationalPeriodInclusion A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨m, hm, w, hw⟩ := Tate.exists_nsmul_eq_one_tmul v
  have h := congrArg (u.rationalPeriodInclusion A) hw
  rw [map_nsmul, hv, nsmul_zero, rationalPeriodInclusion_tmul, one_smul] at h
  have hw0 : w = 0 := Subtype.ext h.symm
  rw [hw0, TensorProduct.tmul_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hw
  calc
    v = (m : ℚ)⁻¹ • ((m : ℚ) • v) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
    _ = 0 := by rw [hw, smul_zero]

theorem mem_range_rationalPeriodInclusion_iff (A : AbelianScheme ComplexBase)
    (x : Fin (u.obj A).dimension → ℂ) :
    x ∈ LinearMap.range (u.rationalPeriodInclusion A) ↔
      ∃ m : ℕ, 0 < m ∧ m • x ∈ (u.obj A).periodLattice := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨m, hm, w, hw⟩ := Tate.exists_nsmul_eq_one_tmul v
    refine ⟨m, hm, ?_⟩
    have he := congrArg (u.rationalPeriodInclusion A) hw
    rw [map_nsmul, rationalPeriodInclusion_tmul, one_smul] at he
    rw [he]
    exact w.property
  · rintro ⟨m, hm, hx⟩
    refine ⟨(m : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨m • x, hx⟩, ?_⟩
    rw [rationalPeriodInclusion_tmul]
    change (m : ℚ)⁻¹ • (m • x) = x
    rw [← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

private theorem exists_common_period_denominator
    (f : (Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ))
    (hf : ∀ x ∈ (u.obj A).periodLattice, f x ∈ LinearMap.range (u.rationalPeriodInclusion B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ (u.obj A).periodLattice, m • f x ∈ (u.obj B).periodLattice := by
  classical
  let e := Module.finBasis ℤ (u.obj A).periodLattice
  choose d hd0 hd using fun i => (u.mem_range_rationalPeriodInclusion_iff B (f (e i))).mp
    (hf (e i) (e i).property)
  let m := ∏ i, d i
  have hm : 0 < m := Finset.prod_pos fun i _ => hd0 i
  have he (i) : m • f (e i) ∈ (u.obj B).periodLattice := by
    have hdvd : d i ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm, mul_smul]
    exact (u.obj B).periodLattice.nsmul_mem (hd i) _
  refine ⟨m, hm, fun x hx => ?_⟩
  let x₀ : (u.obj A).periodLattice := ⟨x, hx⟩
  change m • f (x₀ : Fin (u.obj A).dimension → ℂ) ∈ _
  rw [← e.equivFun.symm_apply_apply x₀, Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_comm]
  exact (u.obj B).periodLattice.smul_mem _ (he i)

/-- A complex linear map carrying periods into rational periods is the
differential of a unique actual rational homomorphism, under Riemann
full faithfulness for integral homomorphisms. -/
theorem existsUnique_rationalHom_of_periods (hR : ComplexTorusFullFaithfulnessStatement)
    (f : (Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ))
    (hf : ∀ x ∈ (u.obj A).periodLattice, f x ∈ LinearMap.range (u.rationalPeriodInclusion B)) :
    ∃! r : Hom0 A B, u.rationalCoordinateDifferential r = f := by
  obtain ⟨m, hm, hm'⟩ := exists_common_period_denominator u f hf
  obtain ⟨g, hg, _⟩ := hR u A B ((m : ℚ) • f) (by
    intro x hx
    change (m : ℚ) • f x ∈ _
    rw [Nat.cast_smul_eq_nsmul]
    exact hm' x hx)
  refine ⟨(m : ℚ)⁻¹ ⊗ₜ[ℤ] g, ?_, ?_⟩
  · change u.rationalCoordinateDifferential ((m : ℚ)⁻¹ ⊗ₜ[ℤ] g) = f
    rw [rationalCoordinateDifferential_tmul, hg, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  · intro r hr
    apply u.rationalCoordinateDifferential_injective hR
    rw [hr, rationalCoordinateDifferential_tmul, hg, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

end Langlands.AbelianScheme.ComplexExponentialSystem
