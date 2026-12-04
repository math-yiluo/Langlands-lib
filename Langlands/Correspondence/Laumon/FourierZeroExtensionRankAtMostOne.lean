import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.TameZeroSwanProof
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof

/-! # Generic Fourier rank for slopes at most one -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The signed generic rank of the Fourier transform of `j_! F[1]` is `-(r(F) + s₀(F))`
when the slopes at infinity are at most one, assuming the Fourier local rank formula. -/
theorem genericRank_fourier_zeroExtendedShift_of_slopes_le_one
    (hRank : FourierLocalRankStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) ⊆ Set.Iic 1) :
    (genericRank ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) : ℝ) =
      -((lisseRank ℓ (gmOpen k) F : ℝ) +
        lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)) := by
  have hAbove (μ : ℝ) (hμ : μ ∈ Set.Ioi 1) :
      slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ :=
    not_not.mp fun hm => (not_le_of_gt hμ) (hF hm)
  have hR : infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) = 0 := by
    rw [infinitySlopeRank_zeroExtendedShift k ℓ zeroExtensionPullback F,
      finsum_mem_finrank_slopeSummand_eq_zero k ℓ _ _ hAbove, neg_zero]
  have hS : infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) = 0 := by
    rw [infinitySlopeSwan_zeroExtendedShift k ℓ zeroExtensionPullback F,
      finsum_mem_slope_mul_finrank_eq_zero k ℓ _ _ hAbove, neg_zero]
  have h := (hRank k ℓ ψ hψ _ (isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse F)).2.1
  rw [hR, hS, Int.cast_zero, sub_zero, add_zero] at h
  exact h.trans (conductorSum_zeroExtendedShift k ℓ localTermsStatement zeroExtensionLocalTerms
    fourierLineFinitePoints F)

/-- Tameness at the origin leaves only the contribution of the lisse rank in the signed
generic rank formula for slopes at most one. -/
theorem genericRank_fourier_zeroExtendedShift_of_tame_zero
    (hRank : FourierLocalRankStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (ht : IsTameLisseAt k ℓ .zero F)
    (hF : slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) ⊆ Set.Iic 1) :
    genericRank ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) =
      -(lisseRank ℓ (gmOpen k) F : ℤ) := by
  have h := genericRank_fourier_zeroExtendedShift_of_slopes_le_one k ℓ hRank ψ hψ F hF
  rw [tameZeroSwan k ℓ F ht, add_zero] at h
  exact_mod_cast h

/-- Each cohomology sheaf of `j_! F[1]` is lisse on `𝔾_m`. -/
theorem isAdicLisseSheaf_zeroExtendedShift_on_gm
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (n : ℤ) :
    ProEtale.IsAdicLisseSheaf ((ProEtale.adicUpperStar ℓ (gmOpen k).ι).obj
      (curveCohomologySheaf ℓ (fourierLine k).left (zeroExtendedShift k ℓ F) n)) :=
  (isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ (fourierLine k) (gmOpen k) F
    (1 + n)).of_iso ((ProEtale.adicUpperStar ℓ (gmOpen k).ι).mapIso
      (curveCohomologySheafShiftIso ℓ (fourierLine k).left
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) 1 n (1 + n) rfl)).symm

end Langlands.Henniart.Laumon
