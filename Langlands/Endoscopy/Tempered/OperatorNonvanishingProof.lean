import Langlands.Endoscopy.Tempered.OperatorNonvanishingStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientProof
import Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerProof

/-! # An operator test before fixing the scalar

This file proves `OperatorNonvanishingStatement`. The operator on the member
with a Whittaker line acts on that line by a scalar, which is nonzero because
the operator is surjective. After the whole family is divided by this scalar,
`fixesGenericOfWhittaker` and `genericCoefficient` give a test on which the
rescaled operator sum is one. The original operator sum therefore takes the
value of the scalar there.
-/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v j i

/-- Pullback along `T b₀` acts on the Whittaker line by a nonzero scalar `c`.
The family `c⁻¹ • T` fixes the generic summands, so `genericCoefficient`
gives an interpolating test at which the operator sum of `T` equals `c`. -/
theorem operatorNonvanishing : OperatorNonvanishingStatement.{g,x,v,j,i} := by
  intro G _ _ _ _ _ _ _ _ μ _ U χ J _ X _ _ R hR T D b₀ hd ho ht
  have hn := Module.nontrivial_of_finrank_pos (R := ℂ)
    (show 0 < Module.finrank ℂ (functionals U χ (R b₀)) by rw [hd]; exact Nat.one_pos)
  obtain ⟨Ω, hΩ⟩ := exists_ne (0 : functionals U χ (R b₀))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Ω hΩ).mp hd (functionalsComap (T b₀) Ω)
  have he (v : X b₀) : Ω.val (T b₀ v) = c • Ω.val v :=
    LinearMap.congr_fun (congrArg Subtype.val hc.symm) v
  have hne : c ≠ 0 := by
    intro h
    apply hΩ
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := ht v
    exact (he w).trans (by rw [h, zero_smul]; rfl)
  let S := fun b => c⁻¹ • T b
  have hfix : FixesGeneric S D U χ := by
    apply fixesGenericOfWhittaker
    · intro b hb
      rwa [show b = b₀ from by_contra fun h => ho b h hb]
    · intro b hb
      obtain rfl : b = b₀ := by_contra fun h => ho b h hb
      refine ⟨Ω, hΩ, LinearMap.ext fun v => ?_⟩
      change Ω.val (c⁻¹ • T b v) = Ω.val v
      rw [map_smul, he, inv_smul_smul₀ hne]
  obtain ⟨_, _, _, _, _, f, _, hf, hval⟩ := genericCoefficient μ U χ R hR S D b₀ hd ho hfix
  have hsum : operatorSum μ R hR S = c⁻¹ • operatorSum μ R hR T := by
    rw [operatorSum, operatorSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ =>
      BaseChange.twistedDistribution_smul μ (R b) (hR b) c⁻¹ (T b).toLinearMap
  rw [hsum, LinearMap.smul_apply, smul_eq_mul] at hval
  have heq : operatorSum μ R hR T f = c := by
    rw [← mul_inv_cancel_left₀ hne (operatorSum μ R hR T f), hval, mul_one]
  refine ⟨f, heq.symm ▸ hne, hf, fun Ψ => ?_⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' Ω hΩ).mp hd Ψ
  rw [heq, ← ha]
  apply LinearMap.ext
  intro v
  change a • Ω.val (T b₀ v) = c • a • Ω.val v
  rw [he, smul_comm]

end Langlands.Endoscopy.Tempered
