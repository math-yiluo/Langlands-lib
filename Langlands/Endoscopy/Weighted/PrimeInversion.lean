import Langlands.Endoscopy.Weighted.PrimeRegular
import Langlands.LinearAlgebra.GMFamiliesSplittingProof

/-! # Arthur's inversion of the functions `d'_Q` at generic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Filter Classical
open scoped Topology RealInnerProductSpace ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- `d'_Q` depends only on the projection of the parameter to `𝔞_Q`. -/
theorem dPrime_paramProj (d : Finset E → StrongDual ℝ a → ℂ) (Q : Finset E)
    (Λ : StrongDual ℝ a) :
    dPrime R a d Q (paramProj a (faceSpace R a Q) Λ) = dPrime R a d Q Λ := by
  unfold dPrime
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  have hsub := (Finset.mem_filter.mp hQ').2
  rw [famRestrict_paramProj Λ d hsub, restrictParam_paramProj (faceSpace_le Q) le_rfl,
    restrictParam_paramProj (faceSpace_le Q) (faceSpace_mono hsub)]

/-- `θ_P` is a polynomial in the parameter, hence smooth. -/
theorem contDiff_theta (b : Submodule ℝ E) (S : Finset E) : ContDiff ℝ ∞ (theta b S) := by
  have h (v : b) : ContDiff ℝ ∞ fun μ : StrongDual ℝ b => Complex.I * ((μ v : ℝ) : ℂ) := by
    have h₁ : ContDiff ℝ ∞ (fun μ : StrongDual ℝ b => μ v) := contDiff_id.clm_apply contDiff_const
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₁)
  unfold theta thetaOf
  exact contDiff_const.mul (contDiff_prod fun i _ => h (i : b))

/-- `θ_P` vanishes on the wall of each simple root. -/
theorem theta_eq_zero_of_mem {b : Submodule ℝ E} {S : Finset E} {v : b}
    (hv : v ∈ simpleRoots b S) {μ : StrongDual ℝ b} (hμ : μ v = 0) : theta b S μ = 0 := by
  unfold theta thetaOf
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨v, hv⟩) ?_)
  simp [hμ]

/-- The family equal to `θ_P` on the chamber `P` and to `0` on the other chambers. -/
theorem isFamily_chamberTheta (P : Finset E) :
    IsFamily R a (fun S Λ => if S = P then theta a P Λ else 0) := by
  refine ⟨fun S _ => ?_, fun S _ S' _ v hadj Λ hΛ => ?_⟩
  · by_cases h : S = P
    · simp only [h, ite_true]
      exact contDiff_theta a P
    · simp only [h, ite_false]
      exact contDiff_const
  · by_cases h₁ : S = P <;> by_cases h₂ : S' = P
    · simp [h₁, h₂]
    · subst h₁
      simp only [ite_true, h₂, ite_false]
      exact theta_eq_zero_of_mem hadj.1 hΛ
    · subst h₂
      simp only [h₁, ite_false, ite_true]
      exact (theta_eq_zero_of_mem hadj.2.1 (by rw [map_neg, hΛ, neg_zero])).symm
    · simp [h₁, h₂]

/-- **Arthur's inversion formula** (Arthur 1981, (6.2)): at generic parameters,
`φ = ∑_{Q ⊇ P} θ_P θ_P^Q⁻¹ c'_Q` for the functions `c'_Q = d'_Q` of the family constant on
chambers equal to the smooth function `φ`. It is the splitting formula for the family that is
`θ_P` on `P` and `0` elsewhere. -/
theorem exists_dPrime_inversion (hR : IsRootSet R) (ha : IsLeviSpace R a) {P : Finset E}
    (hP : P ∈ parabolics R a) {φ : StrongDual ℝ a → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ E₀ : Finset a, (0 : a) ∉ E₀ ∧ ∀ Λ : StrongDual ℝ a, (∀ e ∈ E₀, Λ e ≠ 0) →
      theta a P Λ ≠ 0 →
      φ Λ = ∑ Q ∈ (faces R a).filter (· ⊆ P),
        theta a P Λ * (theta a (P ∩ leviRoots R Q) Λ)⁻¹ * dPrime R a (fun _ => φ) Q Λ := by
  let c : Finset E → StrongDual ℝ a → ℂ := fun S Λ => if S = P then theta a P Λ else 0
  have hc : IsFamily R a c := isFamily_chamberTheta P
  have hd : IsFamily R a (fun _ => φ) := ⟨fun _ _ => hφ, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨E₀, h0, hE⟩ := splittingFormula.{u} R a hR ha c (fun _ => φ) hc hd
  refine ⟨E₀, h0, fun Λ hΛ hθ => ?_⟩
  have h := hE Λ hΛ
  have hl : cM R a (familyMul a c (fun _ => φ)) Λ = φ Λ := by
    unfold cM familyMul
    rw [Finset.sum_eq_single P]
    · simp only [c, ite_true]
      rw [mul_comm (theta a P Λ), mul_assoc, mul_inv_cancel₀ hθ, mul_one]
    · intro S _ hSP
      simp [c, hSP]
    · intro hPn
      exact absurd hP hPn
  have hr : ∀ Q ∈ faces R a, cQM R a c Q Λ =
      if Q ⊆ P then theta a P Λ * (theta a (P ∩ leviRoots R Q) Λ)⁻¹ else 0 := by
    intro Q hQ
    rw [cQM_eq_sum_chambers hR hQ]
    split_ifs with hQP
    · rw [Finset.sum_eq_single P]
      · simp [c]
      · intro S _ hSP
        simp [c, hSP]
      · intro hPn
        exact absurd (Finset.mem_filter.mpr ⟨hP, hQP⟩) hPn
    · refine Finset.sum_eq_zero fun S hS => ?_
      have hS' := (Finset.mem_filter.mp hS).2
      have hSP : S ≠ P := fun he => hQP (he ▸ hS')
      simp [c, hSP]
  rw [hl] at h
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [hr Q hQ, dPrime_paramProj]
  split_ifs <;> simp

end Langlands.Endoscopy.Weighted
