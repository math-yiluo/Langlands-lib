import Langlands.Stabilization.Local.Archimedean.DiscriminantBound

/-! # Discriminant bounds from the stable recursion

The comparison of root products and the increase of the exponent in the proof of
Mœglin–Waldspurger, IX.3.3, are combined in `IsBoundedWithExponent.mono`.
The estimates use no division by a discriminant. -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v

/-- Each factor in the root product is a norm. -/
theorem rootDiscriminant_nonneg {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Finset (E →ₗ[ℝ] ℂ)) (X : E) : 0 ≤ rootDiscriminant R X :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

/-- The product of the operator norm bounds controls the discriminant on a bounded set. -/
theorem exists_rootDiscriminant_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : Set E} (hu : Bornology.IsBounded u)
    (F : Finset (E →ₗ[ℝ] ℂ)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ u, rootDiscriminant F X ≤ B := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hu
  refine ⟨∏ α ∈ F, ‖LinearMap.toContinuousLinearMap α‖ * max r 0,
    Finset.prod_nonneg fun α _ => mul_nonneg (norm_nonneg _) (le_max_right _ _),
    fun X hX => ?_⟩
  unfold rootDiscriminant
  refine Finset.prod_le_prod₀ (fun α _ => norm_nonneg _) fun α _ => ?_
  calc ‖α X‖ = ‖LinearMap.toContinuousLinearMap α X‖ := by
        rw [LinearMap.coe_toContinuousLinearMap']
    _ ≤ ‖LinearMap.toContinuousLinearMap α‖ * ‖X‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖LinearMap.toContinuousLinearMap α‖ * max r 0 :=
        mul_le_mul_of_nonneg_left ((hr X hX).trans (le_max_left _ _)) (norm_nonneg _)

/-- On a bounded set one may enlarge both the set of roots and the exponent. -/
theorem IsBoundedWithExponent.mono {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u reg : Set E} {F R : Finset (E →ₗ[ℝ] ℂ)} {M N : ℕ} {φ : E → ℂ}
    (hφ : IsBoundedWithExponent u reg F M φ) (hu : Bornology.IsBounded u)
    (hFR : F ⊆ R) (hMN : M ≤ N) : IsBoundedWithExponent u reg R N φ := by
  obtain ⟨C, hC⟩ := hφ
  obtain ⟨P, hP₀, hP⟩ := exists_rootDiscriminant_le hu (R \ F)
  obtain ⟨B, -, hB⟩ := exists_rootDiscriminant_le hu R
  refine ⟨max C 0 * P ^ M * B ^ (N - M), fun X hX => ?_⟩
  have hsplit : rootDiscriminant R X = rootDiscriminant F X * rootDiscriminant (R \ F) X := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hFR).symm
  have hpow : rootDiscriminant R X ^ N =
      rootDiscriminant R X ^ M * rootDiscriminant R X ^ (N - M) := by
    rw [← pow_add, Nat.add_sub_cancel' hMN]
  rw [hpow, ← mul_assoc]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (rootDiscriminant_nonneg _ _) (hB X hX.1) _)
    (pow_nonneg (rootDiscriminant_nonneg _ _) _)
    (mul_nonneg (le_max_right _ _) (pow_nonneg hP₀ _))
  rw [hsplit, mul_pow, ← mul_assoc]
  exact mul_le_mul ((hC X hX).trans (le_max_left _ _))
    (pow_le_pow_left₀ (rootDiscriminant_nonneg _ _) (hP X hX.1) _)
    (pow_nonneg (rootDiscriminant_nonneg _ _) _) (le_max_right _ _)

/-- Put the base and all correction terms over the same discriminant power before summing. -/
theorem boundTransfer : BoundTransferStatement.{u} := by
  intro E _ _ _ u reg hu R n Rs a τ φ base ψ Nb N Nφ hNb hNφ hRs hτ hφ hbase hψ
  choose T hT using hτ
  obtain ⟨cb, hb⟩ := hbase.mono hu (Finset.Subset.refl R) hNb
  have hφR : ∀ i, IsBoundedWithExponent u reg R N (φ i) :=
    fun i => (hφ i).mono hu (hRs i) (hNφ i)
  choose C hC using hφR
  refine ⟨cb + ∑ i, ‖a i‖ * max (T i) 0 * C i, fun X hX => ?_⟩
  have hD0 : 0 ≤ rootDiscriminant R X := rootDiscriminant_nonneg _ _
  rw [hψ X hX]
  calc ‖base X - ∑ i, a i * τ i X * φ i X‖ * rootDiscriminant R X ^ N
      ≤ (‖base X‖ + ∑ i, ‖a i‖ * ‖τ i X‖ * ‖φ i X‖) * rootDiscriminant R X ^ N := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD0 _)
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ = ‖base X‖ * rootDiscriminant R X ^ N +
          ∑ i, ‖a i‖ * ‖τ i X‖ * (‖φ i X‖ * rootDiscriminant R X ^ N) := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ _ := by
        refine add_le_add (hb X hX) (Finset.sum_le_sum fun i _ => ?_)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ((hT i X hX.1).trans (le_max_left _ _)) (norm_nonneg _))
          (hC i X hX) (mul_nonneg (norm_nonneg _) (pow_nonneg hD0 _))
          (mul_nonneg (norm_nonneg _) (le_max_right _ _))

/-- Induct on groups, keeping all operators in the induction hypothesis. -/
theorem stableBound : StableBoundStatement.{u,v} := by
  intro E _ _ _ u reg hu S hw H
  refine S.wf.induction
    (C := fun H => ∀ U, IsUniformlyDiscriminantBounded u reg (S.roots H) (S.stable H U)) H ?_
  intro H ih U
  obtain ⟨n, H', U', a, τ, hsm, hroots, hτ, hrec⟩ := S.recursion H U
  obtain ⟨N₀, hN₀⟩ := hw H U
  have hN : ∀ i, ∃ N : ℕ, ∀ ψ ∈ S.stable (H' i) (U' i),
      IsBoundedWithExponent u reg (S.roots (H' i)) N ψ :=
    fun i => ih (H' i) (hsm i) (U' i)
  choose Ns hNs using hN
  -- The recursive groups and operators are fixed before the choice of a stable function.
  refine ⟨max N₀ (Finset.univ.sup Ns), fun φ hφ => ?_⟩
  obtain ⟨base, hbase, ψ, hψ, heq⟩ := hrec φ hφ
  exact boundTransfer u reg hu (S.roots H) n (fun i => S.roots (H' i)) a τ ψ base φ N₀ _ Ns
    (le_max_left _ _)
    (fun i => (Finset.le_sup (f := Ns) (Finset.mem_univ i)).trans (le_max_right _ _))
    hroots hτ (fun i => hNs i (ψ i) (hψ i)) (hN₀ base hbase) heq

/-- The single transfer estimate and its iteration along the stable recursion. -/
theorem discriminantBound : DiscriminantBoundStatement.{u,v} :=
  ⟨boundTransfer, stableBound⟩

end Langlands.Stabilization.Local.Archimedean
