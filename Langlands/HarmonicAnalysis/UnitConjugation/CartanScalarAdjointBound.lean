import Langlands.HarmonicAnalysis.UnitConjugation.CartanExponentCutoff

/-! # Bounded adjoint actions force bounded scalar exponents modulo the center -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u v w

variable (F : Type u) [NontriviallyNormedField F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

/-- Scalar conjugation on the individual block \(p_i A p_j\). -/
theorem idempotentScalarUnits_conj_block (t : I → Fˣ) (x : A) (i j : I) :
    conjugationLinearEquiv F (idempotentScalarUnits F hp t) (p i * x * p j) =
      (((t i * (t j)⁻¹ : Fˣ) : F)) • (p i * x * p j) := by
  classical
  let a := idempotentScalarUnits F hp t
  have hLeft : (a : A) * p i = (t i : F) • p i := by
    dsimp only [a]
    rw [idempotentScalarUnits_val, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, (hp.idem i).eq]
    · intro k _ hk
      rw [smul_mul_assoc, hp.ortho hk, smul_zero]
    · simp
  have hRight : p j * ((a⁻¹ : Aˣ) : A) = (((t j)⁻¹ : Fˣ) : F) • p j := by
    dsimp only [a]
    rw [← map_inv, idempotentScalarUnits_val, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm, (hp.idem j).eq]
      rfl
    · intro k _ hk
      rw [mul_smul_comm, hp.ortho hk.symm, smul_zero]
    · simp
  calc
    _ = ((a : A) * p i) * x * (p j * ((a⁻¹ : Aˣ) : A)) := by
      simp only [a, conjugationLinearEquiv_apply, mul_assoc]
    _ = _ := by rw [hLeft, hRight, smul_mul_assoc, smul_mul_smul_comm]; rfl

/-- A bound by the \(D\)-th norm power on the scalar unit's adjoint action
and its inverse gives an exponent box modulo the center. -/
def CartanScalarAdjointBoundStatement : Prop :=
  ∀ (π : Fˣ), 1 < ‖(π : F)‖ →
    ∀ (n : I → ℤ) (D : ℕ),
      let a := idempotentScalarUnits F hp (fun i => π ^ n i)
      (∀ x : A, ‖conjugationLinearEquiv F a x‖ ≤ ‖(π : F)‖ ^ D * ‖x‖) →
      (∀ x : A, ‖conjugationLinearEquiv F a⁻¹ x‖ ≤ ‖(π : F)‖ ^ D * ‖x‖) →
      ∃ z ∈ Subgroup.center Aˣ, ∃ m : I → ℤ,
        (∀ i, 0 ≤ m i ∧ m i ≤ (Fintype.card I * D : ℕ)) ∧
        a = z * idempotentScalarUnits F hp (fun i => π ^ m i)

theorem cartanScalarAdjointBound : CartanScalarAdjointBoundStatement F hp := by
  classical
  intro π hπ n D a hAd hAdInv
  have hpow (m : I → ℤ) (x : A) (i j : I) :
      ‖conjugationLinearEquiv F (idempotentScalarUnits F hp (fun k => π ^ m k))
        (p i * x * p j)‖ = ‖(π : F)‖ ^ (m i - m j) * ‖p i * x * p j‖ := by
    rw [idempotentScalarUnits_conj_block, norm_smul, ← zpow_sub, Units.val_zpow_eq_zpow_val, norm_zpow]
  have hinv : a⁻¹ = idempotentScalarUnits F hp (fun i => π ^ (-n i)) := by
    change (idempotentScalarUnits F hp (fun i => π ^ n i))⁻¹ = _
    rw [← map_inv]
    congr 1
    funext i
    rw [Pi.inv_apply, zpow_neg]
  have hDiff (x : A) (i j : I) (hij : p i * x * p j ≠ 0) :
      n i - n j ≤ (D : ℤ) ∧ n j - n i ≤ (D : ℤ) := by
    have h1 := hAd (p i * x * p j)
    have h2 := hAdInv (p i * x * p j)
    change ‖conjugationLinearEquiv F (idempotentScalarUnits F hp (fun k => π ^ n k))
      (p i * x * p j)‖ ≤ _ at h1
    rw [hpow] at h1
    rw [hinv, hpow, show -n i - -n j = n j - n i by omega] at h2
    have hPos : 0 < ‖p i * x * p j‖ := norm_pos_iff.mpr hij
    rw [← zpow_natCast] at h1 h2
    exact ⟨(zpow_le_zpow_iff_right₀ hπ).1 (le_of_mul_le_mul_right h1 hPos),
      (zpow_le_zpow_iff_right₀ hπ).1 (le_of_mul_le_mul_right h2 hPos)⟩
  rcases cartanExponentCutoff F hp π n D with ⟨s, hne, hGap⟩ | hBox
  · exfalso
    apply hne
    let e := ∑ i ∈ s, p i
    have hCut (i : I) : p i * e = if i ∈ s then p i else 0 := by
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]
        exact hp.toOrthogonalIdempotents.mul_sum_of_mem hi
      · rw [ite_eq_right hi]
        exact hp.toOrthogonalIdempotents.mul_sum_of_notMem hi
    have hCut' (i : I) : e * p i = if i ∈ s then p i else 0 := by
      have hc : Commute (p i) e := by
        apply Commute.sum_right
        intro j _
        by_cases hij : i = j
        · subst j
          exact Commute.refl _
        · exact (hp.ortho hij).trans (hp.ortho (fun h => hij h.symm)).symm
      exact hc.eq.symm.trans (hCut i)
    apply Subalgebra.mem_center_iff.mpr
    intro x
    have hX : x = ∑ i, ∑ j, p i * x * p j := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hp.complete, one_mul, mul_one]
    change Commute x e
    rw [hX]
    apply Commute.sum_left
    intro i _
    apply Commute.sum_left
    intro j _
    have hLeft : e * (p i * x * p j) = (if i ∈ s then p i else 0) * x * p j := by
      rw [← hCut']
      simp only [mul_assoc]
    have hRight : p i * x * p j * e = p i * x * (if j ∈ s then p j else 0) := by
      rw [← hCut, mul_assoc (p i * x)]
    change p i * x * p j * e = e * (p i * x * p j)
    rw [hLeft, hRight]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · rw [ite_eq_left hi, ite_eq_left hj]
    · have hz : p i * x * p j = 0 := by
        by_contra h
        exact (not_lt_of_ge (hDiff x i j h).1) (hGap i hi j hj)
      simp only [ite_eq_left hi, ite_eq_right hj, mul_zero, hz]
    · have hz : p i * x * p j = 0 := by
        by_contra h
        exact (not_lt_of_ge (hDiff x i j h).2) (hGap j hj i hi)
      simp only [ite_eq_left hj, ite_eq_right hi, zero_mul, hz]
    · simp only [ite_eq_right hi, ite_eq_right hj, mul_zero, zero_mul]
  · exact hBox

end Langlands.HarmonicAnalysis.UnitConjugation
