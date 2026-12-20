import Langlands.Endoscopy.Weighted.LeviRegrouping
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! # Successive relative determinants and the finite Levi descent sum -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily Module

universe u v

section Projection

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W Z : Submodule ℝ E}

/-- Compute the addition factor using any basis of the first space, projecting
its columns off the second space. The projected family may be dependent. -/
private theorem projected_volume {I : Type*} [Fintype I] (b : Basis I ℝ U)
    (hdim : finrank ℝ U + finrank ℝ W = finrank ℝ Z) :
    gramVolume (fun i => Wᗮ.starProjection (b i : E)) =
      measureFactor U W Z * gramVolume b := by
  let w := stdOrthonormalBasis ℝ W
  have hw : gramVolume w.toBasis = 1 := by
    rw [OrthonormalBasis.coe_toBasis, gramVolume_eq_sqrt_det,
      Matrix.gram_eq_one_iff_orthonormal.mpr w.orthonormal, Matrix.det_one, Real.sqrt_one]
  rw [← gramVolume_join_orthogonalProjection W w (fun i => (b i : E)),
    RootRestriction.gramVolume_sum_swap]
  have hv := gramVolume_sum_eq_measureFactor b w.toBasis hdim
  rw [hw, mul_one, OrthonormalBasis.coe_toBasis] at hv
  exact hv

/-- The two orthogonal summands of `W` can be projected away successively. -/
private theorem project_twice (h : V ≤ W) (x : E) :
    (W ⊓ Vᗮ : Submodule ℝ E)ᗮ.starProjection (Vᗮ.starProjection x) =
      Wᗮ.starProjection x := by
  have hw := Wᗮ.starProjection_apply_mem x
  apply Submodule.eq_starProjection_of_mem_orthogonal (Submodule.orthogonal_le inf_le_left hw)
  apply (W ⊓ Vᗮ : Submodule ℝ E).le_orthogonal_orthogonal
  refine ⟨?_, Vᗮ.sub_mem (Vᗮ.starProjection_apply_mem x) (Submodule.orthogonal_le h hw)⟩
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    sub_sub_sub_cancel_left]
  exact W.sub_mem (W.starProjection_apply_mem x) (h (V.starProjection_apply_mem x))

private theorem projected_basis_volume
    (hUV : measureFactor U V (U ⊔ V) ≠ 0)
    (h₁ : finrank ℝ U + finrank ℝ V = finrank ℝ (U ⊔ V : Submodule ℝ E))
    (h₂ : finrank ℝ U = finrank ℝ ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E))
    {I : Type*} [Fintype I] (b : Basis I ℝ U) :
    ∃ a : Basis I ℝ ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E),
      (∀ i, (a i : E) = Vᗮ.starProjection (b i : E)) ∧
      gramVolume a = measureFactor U V (U ⊔ V) * gramVolume b := by
  let p : I → ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E) := fun i =>
    ⟨Vᗮ.starProjection (b i : E), by
      refine ⟨?_, Vᗮ.starProjection_apply_mem _⟩
      rw [Submodule.starProjection_orthogonal_val]
      exact (U ⊔ V : Submodule ℝ E).sub_mem (Submodule.mem_sup_left (b i).property)
        (Submodule.mem_sup_right (V.starProjection_apply_mem _))⟩
  have hp : gramVolume p = measureFactor U V (U ⊔ V) * gramVolume b :=
    projected_volume b h₁
  have hi : LinearIndependent ℝ p := by
    rw [← gramVolume_ne_zero_iff, hp]
    exact mul_ne_zero hUV ((gramVolume_ne_zero_iff _).mpr b.linearIndependent)
  have hc := (finrank_eq_card_basis b).symm.trans h₂
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' p hi hc, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨fun _ => rfl, hp⟩

end Projection

/-- Factor the absolute addition determinant by first removing `V` from `W`. -/
theorem relativeFactor : RelativeFactorStatement.{v} := by
  intro E _ _ _ U V W Z hVW hWZ hUZ
  by_cases hUV : Disjoint U V
  · have h₁ : finrank ℝ U + finrank ℝ V = finrank ℝ (U ⊔ V : Submodule ℝ E) := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
      rw [hUV.eq_bot, finrank_bot, add_zero] at hd
      exact hd.symm
    have hA := Submodule.finrank_add_inf_finrank_orthogonal
      (le_sup_right : V ≤ U ⊔ V)
    have hB := Submodule.finrank_add_inf_finrank_orthogonal hVW
    have hC := Submodule.finrank_add_inf_finrank_orthogonal (hVW.trans hWZ)
    rw [inf_comm] at hA hB hC
    have h₂ : finrank ℝ U = finrank ℝ ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E) := by omega
    by_cases hdim : finrank ℝ U + finrank ℝ W = finrank ℝ Z
    · have hdim' : finrank ℝ ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E) +
          finrank ℝ (W ⊓ Vᗮ : Submodule ℝ E) = finrank ℝ (Z ⊓ Vᗮ : Submodule ℝ E) := by
        omega
      have hn : measureFactor U V (U ⊔ V) ≠ 0 :=
        (measureFactor_ne_zero_iff le_sup_left le_sup_right).mpr ⟨hUV, rfl⟩
      let b := (stdOrthonormalBasis ℝ U).toBasis
      obtain ⟨a, ha, hv⟩ := projected_basis_volume hn h₁ h₂ b
      have h := projected_volume a hdim'
      simp only [ha, project_twice hVW, hv] at h
      rw [projected_volume b hdim] at h
      apply mul_right_cancel₀ ((gramVolume_ne_zero_iff _).mpr b.linearIndependent)
      rw [h]
      ac_rfl
    · have hdim' : ¬ finrank ℝ ((U ⊔ V) ⊓ Vᗮ : Submodule ℝ E) +
          finrank ℝ (W ⊓ Vᗮ : Submodule ℝ E) = finrank ℝ (Z ⊓ Vᗮ : Submodule ℝ E) := by
        omega
      simp only [measureFactor, ite_eq_right hdim, ite_eq_right hdim', mul_zero]
  · have h₁ : measureFactor U V (U ⊔ V) = 0 := by
      by_contra hn
      exact hUV ((measureFactor_ne_zero_iff le_sup_left le_sup_right).mp hn).1
    have h₂ : measureFactor U W Z = 0 := by
      by_contra hn
      exact hUV (((measureFactor_ne_zero_iff hUZ hWZ).mp hn).1.mono_right hVW)
    rw [h₁, zero_mul, h₂]

namespace LeviSpaces

variable {ι : Type u} [SemilatticeSup ι] [OrderBot ι] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : LeviSpaces ι E)

private theorem recover_flat (A : ι) : (D.relative A)ᗮ ⊓ D.flat ⊥ = D.flat A := by
  rw [relative, inf_comm (D.flat ⊥),
    Submodule.orthogonal_inf_orthogonal_inf_of_le (D.antitone bot_le)]

theorem relative_injective : Function.Injective D.relative := by
  intro A B h
  apply D.injective
  rw [← D.recover_flat A, ← D.recover_flat B, h]

theorem relative_sup (h : ∀ A B, D.flat (A ⊔ B) = D.flat A ⊓ D.flat B) (A B : ι) :
    D.relative (A ⊔ B) = D.relative A ⊔ D.relative B := by
  have hflat : (D.relative A ⊔ D.relative B)ᗮ ⊓ D.flat ⊥ = D.flat (A ⊔ B) := by
    rw [← Submodule.inf_orthogonal, h, ← D.recover_flat A, ← D.recover_flat B,
      inf_inf_distrib_right]
  have hle : D.relative A ⊔ D.relative B ≤ D.flat ⊥ := sup_le inf_le_left inf_le_left
  rw [relative, ← hflat, inf_comm, Submodule.orthogonal_inf_orthogonal_inf_of_le hle]

@[simp] theorem dFrom_bot (H L T : ι) : D.dFrom ⊥ H L T = D.d H L T := by
  simp [dFrom, d]

theorem d_mul_dFrom (h : ∀ A B, D.flat (A ⊔ B) = D.flat A ⊓ D.flat B)
    (H L B T R : ι) :
    D.d R L B * D.dFrom B H R T =
      if B ≤ T ∧ R = L ⊔ B then D.d H L T else 0 := by
  by_cases hBT : B ≤ T
  · by_cases hR : R = L ⊔ B
    · rw [ite_eq_left ⟨hBT, hR⟩, hR]
      by_cases hLT : L ≤ H ∧ T ≤ H
      · have hRH := sup_le hLT.1 (hBT.trans hLT.2)
        rw [d, ite_eq_left ⟨le_sup_left, le_sup_right⟩, dFrom,
          ite_eq_left ⟨le_sup_right, hBT, hRH, hLT.2⟩, d, ite_eq_left hLT,
          D.relative_sup h]
        exact relativeFactor E _ _ _ _ (D.relative_mono hBT)
          (D.relative_mono hLT.2) (D.relative_mono hLT.1)
      · have h₀ : ¬ (B ≤ L ⊔ B ∧ B ≤ T ∧ L ⊔ B ≤ H ∧ T ≤ H) :=
          fun hp => hLT ⟨le_sup_left.trans hp.2.2.1, hp.2.2.2⟩
        rw [dFrom, ite_eq_right h₀, mul_zero, d, ite_eq_right hLT]
    · have h₀ : D.d R L B = 0 := by
        by_contra hn
        have hs := ((D.d_ne_zero_iff R L B).mp hn).2.2.2
        exact hR (D.relative_injective (hs.symm.trans (D.relative_sup h L B).symm))
      simp [h₀, hR]
  · simp [dFrom, hBT]

end LeviSpaces

theorem successiveFactors : SuccessiveFactorsStatement.{u,v} := by
  intro ι _ _ E _ _ _ D h
  exact ⟨D.dFrom_bot, D.d_mul_dFrom h⟩

theorem descentSum : DescentSumStatement.{u,v} := by
  intro ι _ _ _ E _ _ _ D h H L c f J hf
  let g (R B T : ι) : ℂ :=
    if B ≤ T ∧ R = L ⊔ B then (D.d H L T : ℂ) * (c B * J B T) else 0
  have row (R : ι) (hR : R ≤ H) (B : ι) :
      (D.d R L B : ℂ) * c B * f R = ∑ T, g R B T := by
    calc
      _ = (D.d R L B : ℂ) * c B * ∑ T, (D.dFrom B H R T : ℂ) * J B T := by
        by_cases hn : D.d R L B = 0
        · simp [hn]
        · rw [hf R B hR hn]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [mul_mul_mul_comm, ← Complex.ofReal_mul, D.d_mul_dFrom h]
        simp only [g, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  have column (B T : ι) :
      (∑ R with R ≤ H, g R B T) =
        if B ≤ T then (D.d H L T : ℂ) * (c B * J B T) else 0 := by
    by_cases hBT : B ≤ T
    · by_cases hn : D.d H L T = 0
      · simp [g, hn]
      · obtain ⟨hL, hT, -⟩ := (D.d_ne_zero_iff H L T).mp hn
        have hmem : L ⊔ B ≤ H := sup_le hL (hBT.trans hT)
        simp only [g, hBT, true_and, ite_true]
        rw [Finset.sum_ite_eq']
        simp [hmem]
    · simp [g, hBT]
  calc
    _ = ∑ R with R ≤ H, ∑ T, ∑ B, g R B T := by
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [LeviSpaces.inducedCoefficient, Finset.sum_mul, Finset.sum_comm (f := fun T B => g R B T)]
      exact Finset.sum_congr rfl fun B _ => row R (Finset.mem_filter.mp hR).2 B
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun B _ => column B T

/-- The relative determinant identity, its Levi specialization and finite regrouping. -/
theorem leviRegrouping : LeviRegroupingStatement.{u,v} :=
  ⟨relativeFactor, successiveFactors, descentSum⟩

end Langlands.Endoscopy.Weighted
