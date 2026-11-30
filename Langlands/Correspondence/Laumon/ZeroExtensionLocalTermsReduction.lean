import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.PointSwanInvariance
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk
import Langlands.Correspondence.Laumon.CompactSupportOpenImmersion
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReductionStatement

/-!
# Local terms of an extension by zero from the well-definedness of the local terms

Proof of `ZeroExtensionLocalTermsReductionStatement`: `LocalTermsStatement` implies
`ZeroExtensionLocalTermsStatement` (Laumon (2.2.1), p. 155, with the boundary terms of
Théorème (2.2.1.2), p. 156).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Local terms of an extension by zero, from the well-definedness of the local terms**
(Laumon (2.2.1), p. 155; the boundary terms of Théorème (2.2.1.2), p. 156). -/
theorem zeroExtensionLocalTermsStatement_of_localTermsStatement
    (h : LocalTermsStatement.{u}) : ZeroExtensionLocalTermsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ U _ F
  obtain ⟨-, -, -, -, -, hSwan, hOpen, -⟩ := (h k ℓ X).2.1 (zeroExtendedLisse k ℓ X U F)
  have hU := isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ X U F
  have hr := genericRank_zeroExtendedLisse k ℓ X U F
  refine ⟨hr, fun z hz ↦ ?_, fun z hz ↦ ?_,
    compactEulerCharacteristic_openImmersionLowerShriek k ℓ (openOverHom X U) (lisseComplex ℓ U F)⟩
  · obtain ⟨h₁, h₂⟩ := hOpen U hU z hz
    refine ⟨h₁.trans hr, h₂, ?_⟩
    simp only [totalConductor, h₁, h₂]
    ring
  · have h₁ : stalkRank k ℓ X (zeroExtendedLisse k ℓ X U F) z = 0 :=
      stalkRank_openImmersionLowerShriek_eq_zero k ℓ X U (lisseComplex ℓ U F) z hz
    have h₂ : localSwanTerm X.left ℓ (zeroExtendedLisse k ℓ X U F) z =
        lissePointSwan X.left ℓ U F z := by
      rw [localSwanTerm, finsum_eq_single _ 0]
      · rw [hSwan 0 U (hU 0) z,
          lissePointSwan_eq_of_iso (zeroExtendedLisseCohomologyZeroLisseIso k ℓ X U F)]
        simp
      · intro n hn
        rw [hSwan n U (hU n) z, lissePointSwan_eq_zero
          (isZero_zeroExtendedLisseCohomology_restriction k ℓ X U F hn)]
        simp
    refine ⟨h₁, h₂, ?_⟩
    simp only [totalConductor, h₁, h₂, hr]
    push_cast
    ring

/-- `ZeroExtensionLocalTermsReductionStatement`: `LocalTermsStatement` implies
`ZeroExtensionLocalTermsStatement`. -/
theorem zeroExtensionLocalTermsReduction : ZeroExtensionLocalTermsReductionStatement.{u} :=
  zeroExtensionLocalTermsStatement_of_localTermsStatement

end Langlands.Henniart.Laumon
