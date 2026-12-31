import Langlands.Stabilization.Local.Archimedean.RhoFamily
import Langlands.Stabilization.Local.Archimedean.RationalNormalizationProof

/-! # The real normalizing family of Mœglin–Waldspurger IX.5.4

The finite product identity holds for all arguments. Nonintegrality of the root parameters
allows us to differentiate at zero. We use the resulting first derivatives to compute the
face limits in the wall coordinates of `OutsideRootFactors`.
-/

noncomputable section

open Complex Classical
open scoped RealInnerProductSpace
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting

namespace Langlands.Stabilization.Local.Archimedean

universe v

/-- The logarithmic derivative of `Γ₀` away from the nonpositive integers. -/
private def psiZero (z : ℂ) : ℂ := (digamma (z / 2) - digamma ((z + 1) / 2)) / 2

private theorem gammaOne_eq (x : ℂ) : gammaOne x = (psiZero x + psiZero (-x)) / 2 := by
  unfold psiZero gammaOne
  rw [show -x + 1 = 1 - x by ring, add_comm x 1]
  ring

private theorem hasDerivAt_Gamma' {w : ℂ} (hw : ∀ m : ℕ, w ≠ -m) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero hw)]
  exact (differentiableAt_Gamma w hw).hasDerivAt

private theorem half_ne {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : ∀ m : ℕ, s / 2 ≠ -m := by
  intro m h
  apply hs (2 * m)
  rw [show s = 2 * (s / 2) by ring, h]
  push_cast
  ring

private theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    HasDerivAt Gammaℝ (Gammaℝ s * ((digamma (s / 2) - Complex.log Real.pi) / 2)) s := by
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_id' s).neg.div_const 2).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : HasDerivAt (fun z : ℂ => Gamma (z / 2))
      (Gamma (s / 2) * digamma (s / 2) * (1 / 2)) s :=
    (hasDerivAt_Gamma' (half_ne hs)).comp s ((hasDerivAt_id' s).div_const 2)
  have h3 : HasDerivAt Gammaℝ _ s := h1.mul h2
  refine h3.congr_deriv ?_
  rw [Gammaℝ_def]
  ring

private theorem hasDerivAt_gammaZero {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    HasDerivAt gammaZero (gammaZero s * psiZero s) s := by
  have hs1 : ∀ m : ℕ, s + 1 ≠ -m := by
    intro m h
    apply hs (m + 1)
    rw [show s = s + 1 - 1 by ring, h]
    push_cast
    ring
  have hn1 : Gammaℝ (s + 1) ≠ 0 := (div_ne_zero_iff.mp (gammaZero_ne_zero hs)).2
  have hA := hasDerivAt_Gammaℝ hs
  have hB := (hasDerivAt_Gammaℝ hs1).comp s ((hasDerivAt_id' s).add_const 1)
  have h : HasDerivAt gammaZero _ s := hA.div hB hn1
  refine h.congr_deriv ?_
  unfold gammaZero psiZero
  field_simp
  ring

private theorem hasDerivAt_realRootRho (N : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    realRootRho N z ≠ 0 ∧
      HasDerivAt (realRootRho N) (realRootRho N z * ((-1 : ℂ) ^ N * psiZero z)) z := by
  have hn := gammaZero_ne_zero hz
  refine ⟨zpow_ne_zero _ hn, ?_⟩
  have h : HasDerivAt (realRootRho N) _ z :=
    (hasDerivAt_zpow ((-1 : ℤ) ^ N) (gammaZero z) (Or.inl hn)).comp z (hasDerivAt_gammaZero hz)
  refine h.congr_deriv ?_
  unfold realRootRho
  rw [zpow_sub_one₀ hn]
  push_cast
  field_simp

private theorem not_neg_nat {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : ∀ m : ℕ, x ≠ -m :=
  fun m h => hx (-m) (by simp [h])

private theorem neg_not_neg_nat {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : ∀ m : ℕ, -x ≠ -m :=
  fun m h => hx m (by simp [neg_inj.mp h])

/-- For a nonintegral root parameter, the correction has value one and complex derivative
`ε Γ₁(x)` at the origin. -/
theorem rhoCorrection_spec (N : ℕ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    rhoCorrection N x 0 = 1 ∧
      HasDerivAt (rhoCorrection N x) ((-1 : ℂ) ^ N * gammaOne x) 0 := by
  obtain ⟨hp, hdp⟩ := hasDerivAt_realRootRho N (not_neg_nat hx)
  obtain ⟨hq, hdq⟩ := hasDerivAt_realRootRho N (neg_not_neg_nat hx)
  refine ⟨?_, ?_⟩
  · simp only [rhoCorrection, zero_div, add_zero, sub_zero]
    field_simp
  have hB : HasDerivAt (fun s : ℂ => realRootRho N (x + s / 2))
      (realRootRho N x * ((-1 : ℂ) ^ N * psiZero x) * (1 / 2)) 0 :=
    hdp.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).div_const 2).const_add x) (by simp)
  have hC : HasDerivAt (fun s : ℂ => realRootRho N (-x - s / 2))
      (realRootRho N (-x) * ((-1 : ℂ) ^ N * psiZero (-x)) * (-(1 / 2))) 0 :=
    hdq.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).div_const 2).const_sub (-x)) (by simp)
  have hD : HasDerivAt (fun s : ℂ => realRootRho N (x + s))
      (realRootRho N x * ((-1 : ℂ) ^ N * psiZero x) * 1) 0 :=
    hdp.comp_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).const_add x) (by simp)
  have hB0 : realRootRho N (x + 0 / 2) ≠ 0 := by simpa using hp
  have hC0 : realRootRho N (-x - 0 / 2) ≠ 0 := by simpa using hq
  have h : HasDerivAt (rhoCorrection N x) _ 0 :=
    (((hasDerivAt_const (0 : ℂ) (realRootRho N (-x))).mul (hB.inv hB0)).mul
      (hC.inv hC0)).mul hD
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply, zero_div, add_zero, sub_zero, gammaOne_eq]
  field_simp
  ring

/-- Regroup the four chamber products by root. This uses no cancellation. -/
theorem rhoChambers_eq_prod {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ)
    (S : Finset E) (Λ : StrongDual ℝ a) :
    rhoChambers a T N x S Λ =
      ∏ β ∈ T, if β ∈ S then 1 else rhoCorrection (N β) (x β) (I * Λ (restrictedCoroot a β)) := by
  simp only [rhoChambers, rhoForward, rhoBackward]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_filter]
  refine Finset.prod_congr rfl fun β _ => ?_
  by_cases hβ : β ∈ S
  · simp [hβ]
  · simp only [hβ, not_false_eq_true, ite_true, ite_false, rhoCorrection, zero_apply, smul_apply,
      smul_eq_mul, ofReal_zero, mul_zero, add_zero, ofReal_mul, ofReal_inv, ofReal_ofNat]
    rw [show -(x β + I * (2⁻¹ * (Λ (restrictedCoroot a β) : ℂ))) =
        -x β - I * (Λ (restrictedCoroot a β) : ℂ) / 2 by ring,
      show x β + I * (2⁻¹ * (Λ (restrictedCoroot a β) : ℂ)) =
        x β + I * (Λ (restrictedCoroot a β) : ℂ) / 2 by ring]
    ac_rfl

/-- The product, complex derivative and Levi face formulas for the real normalizing family. -/
theorem rhoFamily : RhoFamilyStatement.{v} := by
  refine ⟨rhoChambers_eq_prod, fun N x hx => rhoCorrection_spec N hx, ?_⟩
  intro E _ _ _ R a hR ha T N x hT hx
  let f : E → ℝ → ℂ := fun _ _ => 1
  let c : E → ℂ := fun β => ((2 / ⟪β, β⟫ : ℝ) : ℂ)
  let g : E → ℝ → ℂ := fun β t => rhoCorrection (N β) (x β) (I * (c β * t))
  -- Wall coordinates use the projected root, whereas the correction uses its projected coroot.
  have hco (β : E) (Λ : StrongDual ℝ a) :
      (Λ (restrictedCoroot a β) : ℂ) = c β * (Λ (restrictedRoot a β) : ℂ) := by
    simp only [restrictedCoroot, restrictedRoot, map_smul, smul_eq_mul, ofReal_mul, c]
  have heq : rhoChambers a T N x = rootProduct a T f g := by
    funext S Λ
    rw [rhoChambers_eq_prod]
    unfold rootProduct
    refine Finset.prod_congr rfl fun β _ => ?_
    by_cases hβ : β ∈ S
    · simp [hβ, f]
    · simp only [hβ, ite_false, g, hco]
  have hρ (β : E) (hβ : β ∈ T) := rhoCorrection_spec (N β) (hx β hβ)
  have hg (β : E) (hβ : β ∈ T) :
      HasDerivAt (g β) ((-1 : ℂ) ^ N β * gammaOne (x β) * (I * c β)) 0 := by
    have hI : HasDerivAt (fun s : ℂ => I * (c β * s)) (I * c β) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul (c β)).const_mul I
    have h1 : HasDerivAt (fun s : ℂ => rhoCorrection (N β) (x β) (I * (c β * s)))
        ((-1 : ℂ) ^ N β * gammaOne (x β) * (I * c β)) ((0 : ℝ) : ℂ) :=
      (hρ β hβ).2.comp_of_eq _ hI (by simp)
    exact h1.comp_ofReal
  have hn : Normalized R a T f g := by
    intro β hβ
    exact ⟨(hT β hβ).1, (hT β hβ).2, differentiableAt_const _, rfl,
      (hg β hβ).differentiableAt, by simpa [g] using (hρ β hβ).1⟩
  have hder (J : Finset E) (hJ : J ⊆ T) :
      (∏ β ∈ J, (deriv (g β) 0 - deriv (f β) 0)) =
        ∏ β ∈ J, I * ((2 / ⟪β, β⟫ : ℝ) : ℂ) * ((-1 : ℂ) ^ N β * gammaOne (x β)) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    rw [(hg β (hJ hβ)).deriv]
    simp only [f, deriv_const, sub_zero, c]
    exact mul_comm _ _
  have hlim : rootLimits R a T f g = rhoLeviValue R a T N x := by
    funext L
    unfold rootLimits derivativeSum rhoLeviValue
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hder J ((Finset.mem_powerset.mp hJ).trans Finset.inter_subset_left)]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, ← hlim]
    exact rootProduct_limits hR ha hn
  · rw [← hlim]
    exact rootLimits_self hR ha hn
  · rw [heq, coefficient_rootProduct hR ha hn]
    unfold derivativeSum
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hder J (Finset.mem_powerset.mp hJ)]

end Langlands.Stabilization.Local.Archimedean
