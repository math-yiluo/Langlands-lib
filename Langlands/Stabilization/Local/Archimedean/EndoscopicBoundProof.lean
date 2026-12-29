import Langlands.Stabilization.Local.Archimedean.EndoscopicBound

/-! # Discriminant bounds from the endoscopic expansion

In the coordinates of Mœglin–Waldspurger, vol. 2, IX.3.4, a dominated set of roots
contributes a constant multiple of a subproduct of the ambient discriminant.
The remaining factors, including any extra powers of the ambient discriminant,
are continuous on the compact closure of the bounded set. -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v

private theorem discriminant_nonneg {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Finset (E →ₗ[ℝ] ℂ)) (X : E) : 0 ≤ rootDiscriminant R X :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

/-- A dominated set of roots has, up to a positive constant, the discriminant of a subset. -/
theorem rootDiscriminant_dominated {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R' R : Finset (E →ₗ[ℝ] ℂ)} (h : RootsDominated R' R) :
    ∃ K : ℝ, 0 < K ∧ ∃ R₀ ⊆ R, ∀ X, rootDiscriminant R' X = K * rootDiscriminant R₀ X := by
  obtain ⟨ι, r, hinj, h⟩ := h
  refine ⟨∏ β ∈ R', |r β|, Finset.prod_pos fun β hβ => abs_pos.mpr (h β hβ).2.1,
    R'.image ι, ?_, fun X => ?_⟩
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    exact (h β hβ).1
  · unfold rootDiscriminant
    rw [Finset.prod_image hinj, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β hβ => ?_
    calc ‖β X‖ = ‖(r β • ι β) X‖ := by rw [← (h β hβ).2.2]
      _ = |r β| * ‖ι β X‖ := by rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs]

/-- Transfer a single bound to the ambient roots and any larger exponent. The only
    division in the comparison is by the constant from `rootDiscriminant_dominated`. -/
theorem IsBoundedWithExponent.of_rootsDominated {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u reg : Set E} {R' R : Finset (E →ₗ[ℝ] ℂ)}
    {M N : ℕ} {ψ : E → ℂ} (hψ : IsBoundedWithExponent u reg R' M ψ)
    (hu : Bornology.IsBounded u) (hdom : RootsDominated R' R) (hMN : M ≤ N) :
    IsBoundedWithExponent u reg R N ψ := by
  obtain ⟨K, hK, R₀, hR₀, hD⟩ := rootDiscriminant_dominated hdom
  let w := fun X => (rootDiscriminant (R \ R₀) X / K) ^ M * rootDiscriminant R X ^ (N - M)
  have hcont (F : Finset (E →ₗ[ℝ] ℂ)) : Continuous (rootDiscriminant F) := by
    unfold rootDiscriminant
    exact continuous_finsetProd F fun α _ => α.continuous_of_finiteDimensional.norm
  have hw : Continuous w :=
    (((hcont _).div_const K).pow M).mul ((hcont R).pow (N - M))
  obtain ⟨B, hB⟩ := hu.isCompact_closure.bddAbove_image hw.continuousOn
  obtain ⟨C, hC⟩ := hψ
  refine ⟨max C 0 * B, fun X hX => ?_⟩
  have hsplit : rootDiscriminant R X = rootDiscriminant R' X *
      (rootDiscriminant (R \ R₀) X / K) := by
    have hprod : rootDiscriminant R X =
        rootDiscriminant (R \ R₀) X * rootDiscriminant R₀ X := (Finset.prod_sdiff hR₀).symm
    rw [hD X, mul_comm (K * _), ← mul_assoc, div_mul_cancel₀ _ hK.ne', hprod]
  have hpow : rootDiscriminant R X ^ N = rootDiscriminant R' X ^ M * w X := by
    calc
      _ = rootDiscriminant R X ^ M * rootDiscriminant R X ^ (N - M) := by
        rw [← pow_add, Nat.add_sub_cancel' hMN]
      _ = _ := by
        conv_lhs => lhs; rw [hsplit, mul_pow]
        rw [mul_assoc]
  have hw₀ : 0 ≤ w X := mul_nonneg
    (pow_nonneg (div_nonneg (discriminant_nonneg _ _) hK.le) _)
    (pow_nonneg (discriminant_nonneg _ _) _)
  rw [hpow, ← mul_assoc]
  exact mul_le_mul ((hC X hX).trans (le_max_left _ _))
    (hB (Set.mem_image_of_mem w (subset_closure hX.1))) hw₀ (le_max_right _ _)

/-- Bound a finite expansion with bounded coefficients on the regular set. -/
theorem endoscopicTransfer : EndoscopicTransferStatement.{u} := by
  intro E _ _ _ u reg hu R n Rs b ψ φ N Ns hNs hdom hb hψ hφ
  choose T hT using hb
  choose C hC using fun i => (hψ i).of_rootsDominated hu (hdom i) (hNs i)
  refine ⟨∑ i, max (T i) 0 * C i, fun X hX => ?_⟩
  have hD0 : 0 ≤ rootDiscriminant R X := discriminant_nonneg _ _
  rw [hφ X hX]
  calc ‖∑ i, b i X * ψ i X‖ * rootDiscriminant R X ^ N
      ≤ (∑ i, ‖b i X‖ * ‖ψ i X‖) * rootDiscriminant R X ^ N := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD0 _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∑ i, ‖b i X‖ * (‖ψ i X‖ * rootDiscriminant R X ^ N) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul ((hT i X hX).trans (le_max_left _ _)) (hC i X hX)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hD0 _)) (le_max_right _ _)

/-- Take the supremum of the stable exponents before choosing the function. -/
theorem endoscopicExpansionBound : EndoscopicExpansionBoundStatement.{u,v} := by
  intro E _ _ _ u reg hu R S U
  obtain ⟨n, Rs, A, b, hdom, hb, hA, hexp⟩ := S.expansion U
  choose Ns hNs using hA
  refine ⟨Finset.univ.sup Ns, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, heq⟩ := hexp φ hφ
  exact endoscopicTransfer u reg hu R n Rs b ψ φ _ Ns
    (fun i => Finset.le_sup (f := Ns) (Finset.mem_univ i)) hdom hb
    (fun i => hNs i (ψ i) (hψ i)) heq

/-- The transfer estimate and the uniform bound of MW IX.3.4 from the expansion. -/
theorem endoscopicBound : EndoscopicBoundStatement.{u,v} :=
  ⟨endoscopicTransfer, endoscopicExpansionBound⟩

end Langlands.Stabilization.Local.Archimedean
