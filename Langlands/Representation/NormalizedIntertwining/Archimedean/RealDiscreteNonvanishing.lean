import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionFlagMinors
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteInducedNontrivial
import Langlands.Group.GL.UpperBruhatFiltration

/-!
# Strict-cone nonvanishing for real discrete series

The multipliers from trailing flag minors can shift every inversion gap past
the convergence threshold. Real discrete-series induction is nontrivial at
the shifted point, so a regular normalized value in the strict cone is nonzero.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

variable {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}

/-- In the real compact picture one can shift all inversion gaps past any fixed real bound
using inversion weight multipliers whose own inversion gaps are nonnegative. -/
theorem exists_real_inversionWeightMultipliers (s : Fin B.length → ℂ) (c : ℝ) :
    ∃ d : Fin B.length → ℂ, HasInversionWeightMultipliers (F := ℝ) B σ d ∧
      ∀ ij ∈ permutationInversions B.length σ,
        0 ≤ (d ij.1 - d ij.2).re ∧ c < ((s + d) ij.1 - (s + d) ij.2).re := by
  let bound := ∑ i, |(s i).re|
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max c 0 + 2 * bound)
  let d (i : Fin B.length) : ℂ := -(2 * (ℓ : ℂ) * (i.val : ℂ))
  refine ⟨d, hasInversionWeightMultipliers_neg_two_mul_index B σ ℓ, ?_⟩
  intro ij hij
  have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff B.length σ ij).mp hij).1
  have hindex : (ij.1.val : ℝ) + 1 ≤ ij.2.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show ij.1.val < ij.2.val from hlt))
  have hgap : (d ij.1 - d ij.2).re = 2 * (ℓ : ℝ) * ((ij.2.val : ℝ) - ij.1.val) := by
    simp [d, Complex.mul_re]
    ring
  have hℓ₀ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hshift : 2 * (ℓ : ℝ) ≤ (d ij.1 - d ij.2).re := by
    rw [hgap]
    calc
      2 * (ℓ : ℝ) = 2 * (ℓ : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hℓ₀)
  have hab (i : Fin B.length) : |(s i).re| ≤ bound :=
    Finset.single_le_sum (fun j _ => abs_nonneg (s j).re) (Finset.mem_univ i)
  have hs₁ := neg_le_abs (s ij.1).re
  have hs₂ := le_abs_self (s ij.2).re
  have hs : -2 * bound ≤ (s ij.1 - s ij.2).re := by
    rw [Complex.sub_re]
    linarith [hab ij.1, hab ij.2]
  refine ⟨by linarith, ?_⟩
  have hadd :
      ((s + d) ij.1 - (s + d) ij.2).re = (s ij.1 - s ij.2).re + (d ij.1 - d ij.2).re := by
    simp only [Pi.add_apply, Complex.sub_re, Complex.add_re]
    ring
  rw [hadd]
  linarith [le_max_left c 0]

/-- Every regular normalized value on the strict inversion cone is nonzero when the
real inducing blocks are irreducible admissible discrete series. -/
def RealDiscreteStrictNonvanishing : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks ℝ B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧
      ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∀ A, IsNormalizedValue realParameterSystem a σ δ s A → A ≠ 0

theorem realDiscreteStrictNonvanishing : RealDiscreteStrictNonvanishing := by
  intro a N B δ hδ σ s hs A hA
  have hIA (i) := (hδ i).1
  have hdisc (i) := (hδ i).2
  have htemp (i) : IsTemperedBlock realParameterSystem (δ i) := by
    obtain ⟨t, x, hx, hunit, -⟩ := hdisc i
    refine ⟨[x], hx, ?_⟩
    intro y hy
    have h : y = x := List.mem_singleton.mp hy
    subst y
    exact hunit.1
  refine normalizedValue_ne_zero_of_inversionWeightMultipliers (LeviTensor.realCompactFactor N)
    (realPairEpsilon_differentiable a) ?_ (exists_real_inversionWeightMultipliers s) ?_ hA
  · intro ds hds
    have ht := realBlockParameters_tempered hIA htemp hds
    exact (realNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).2 hs a
  · intro t
    let := real_discreteInducedNontrivial N B δ t hIA hdisc
    exact exists_ne (0 : inducedKFinite δ t)

end Langlands.NormalizedIntertwining.Archimedean
