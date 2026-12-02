import Langlands.Correspondence.Laumon.FourierLocalRankReduction
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.FourierStalkEulerProof
import Langlands.Correspondence.Laumon.SwanOneTensorProof
import Langlands.Correspondence.Laumon.InfinityMonodromyRankProof
import Langlands.Correspondence.Laumon.FourierKernelTwistProof
import Langlands.Correspondence.Laumon.ConstantExtensionEulerCharacteristicProof
import Langlands.Correspondence.Laumon.ReflectionTwistRank
import Langlands.Correspondence.Laumon.FourierBaseChangePoints
import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.PerverseInfinityDegreeReduction
import Langlands.Correspondence.Laumon.InfinitySlopeBaseChangeProof
import Langlands.Correspondence.Laumon.CurvePerverseLissityReduction
import Langlands.Correspondence.Laumon.PunctualFreeSpecialization
import Langlands.Correspondence.Laumon.InfinityKernelLineProof
import Langlands.Correspondence.Laumon.FourierInversionReduction
import Langlands.Correspondence.Laumon.WeilRealizationTateTwistProof
import Langlands.Correspondence.Laumon.WeilRealizationRanks

/-!
# Fourier rank formulas from the affine-line Euler–Poincaré formula

The Grothendieck–Ogg–Shafarevich formula on the affine line implies the seven rank identities
of `FourierLocalRankStatement` (Laumon, Proposition (2.3.1.1), pp. 158–159). The comparison of
the arithmetic and Weil transforms and the Weil inversion isomorphism suffice to transport
the ranks in the three inverse identities.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The square of the transform has the generic rank of the input and the stalk ranks of the
reflected input. The Weil inversion isomorphism compares the realizations of the square and
the reflected Tate twist. -/
private theorem fourierSquareRanks {k : Type u} [Field k] [Fintype k] {ℓ : ℕ}
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    let K₂ := (boundedConstructibleArithmeticFourier k ℓ ψ).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
    genericRank ℓ (fourierLine k).left K₂ = genericRank ℓ (fourierLine k).left K ∧
      ∀ x y : (fourierLine k).left.finitePoints, y.1 = (fourierNegation k).left.base x.1 →
        stalkRank k ℓ (fourierLine k) K₂ x = stalkRank k ℓ (fourierLine k) K y := by
  obtain ⟨e, -⟩ := arithmeticFourierWeilComparison k ℓ ψ
  obtain ⟨β⟩ := nonempty_iso_fourierTransform_comp_self (l := ℓ) ψ hψ
  obtain ⟨t⟩ := weilRealizationTateTwist k ℓ (fourierLine k) (-1)
  let iso := (commIsoTwice e).app K ≪≫ β.app ((weilRealization k ℓ (fourierLine k)).obj K) ≪≫
    (reflectionTwistRealizationIso k ℓ t).symm.app K
  obtain ⟨hr, hz⟩ := reflectionTwistRank k ℓ K
  exact ⟨(genericRank_eq_of_weilRealization_iso k ℓ (fourierLine k) iso).trans hr,
    fun x y hxy ↦ (stalkRank_eq_of_weilRealization_iso k ℓ (fourierLine k) iso x).trans (hz x y hxy)⟩

/-- The affine-line Euler–Poincaré formula implies the stalk-rank formula, the three forward
formulas and the three inverse formulas of Laumon's Proposition (2.3.1.1). -/
def FourierLocalRankEulerPoincareReduction : Prop :=
  AffineLineEulerPoincareStatement.{u} → FourierLocalRankStatement.{u}

theorem fourierLocalRank_of_affineLineEulerPoincare :
    FourierLocalRankEulerPoincareReduction.{u} := by
  intro hEP k _ _ ℓ _ _ ψ hψ K hKp
  have hCPL := curvePerverseLissityStatement_of_inputs localTermsStatement closedStalkVanishing
    punctualFreeSpecialization
  have hDegree := perverseInfinityDegree_of_inputs closedStalkVanishing infinityMonodromyRank
  have genericFormula :=
    genericRank_arithmeticFourier_eq localTermsStatement hCPL fourierStalkEulerCharacteristic hEP
      infinityMonodromyRank fourierKernelTwist constantExtensionEulerCharacteristic
      fourierBaseChangePoints infinitySlopeBaseChange infinityKernelLine swanOneTensor hψ
  have nonzeroStalkFormula :=
    stalkRank_arithmeticFourier_of_ne_zero_eq localTermsStatement hCPL
      fourierStalkEulerCharacteristic hEP infinityMonodromyRank fourierKernelTwist
      constantExtensionEulerCharacteristic fourierBaseChangePoints infinitySlopeBaseChange
      infinityKernelLine swanOneTensor hψ
  have originStalkFormula :=
    stalkRank_arithmeticFourier_origin_eq localTermsStatement hCPL
      fourierStalkEulerCharacteristic hEP infinityMonodromyRank fourierKernelTwist
      constantExtensionEulerCharacteristic fourierBaseChangePoints infinitySlopeBaseChange
      infinityKernelLine swanOneTensor hψ
  have hK := hDegree k ℓ K hKp
  let K' := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
  have hK'p := isCurvePerverse_arithmeticFourier k ℓ ψ hψ K hKp
  have hK' := hDegree k ℓ K' hK'p
  obtain ⟨hr, hz⟩ := fourierSquareRanks hψ K
  refine ⟨fun k₁ _ _ _ _ a₁ z hz₁ ↦
    stalkRank_arithmeticFourier_baseChangePoint_eq_conductors fourierStalkEulerCharacteristic hEP
      fourierKernelTwist constantExtensionEulerCharacteristic infinitySlopeBaseChange ψ K k₁ a₁ z
      hz₁,
    genericFormula K hKp hK,
    fun k₁ _ _ _ _ a₁ z ha₁ hz₁ ↦ nonzeroStalkFormula K hKp hK k₁ a₁ z ha₁ hz₁,
    originStalkFormula K hKp hK, ?_, ?_, ?_⟩
  · rw [← hr]
    exact genericFormula K' hK'p hK'
  · intro k₁ _ _ _ _ a₁ z ha₁ hz₁
    obtain ⟨hfinite, hreflect⟩ := (fourierBaseChangePoints k).1 k₁ (-a₁)
    let x : (fourierLine k).left.finitePoints := ⟨_, hfinite⟩
    have hxy : z.1 = (fourierNegation k).left.base x.1 := by simpa [x, hreflect] using hz₁
    rw [← hz x z hxy, ← hr]
    exact nonzeroStalkFormula K' hK'p hK' k₁ (-a₁) x (neg_ne_zero.2 ha₁) rfl
  · intro z hz₀
    rw [← hz z z (by rw [hz₀, (fourierBaseChangePoints k).2.1]), ← hr]
    exact originStalkFormula K' hK'p hK' z hz₀

end Langlands.Henniart.Laumon
