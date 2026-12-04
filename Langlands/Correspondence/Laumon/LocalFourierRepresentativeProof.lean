import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierConcentrationReductionStatement
import Langlands.Correspondence.Laumon.CanonicalExtensionFunctor
import Langlands.Correspondence.Laumon.FourierEndZeroExtension
import Langlands.Correspondence.Laumon.CurveLocalTermsShift
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof

/-!
# Global representatives of the local Fourier inputs

Proof of `Langlands.Henniart.Laumon.LocalFourierRepresentativeStatement` (Laumon 1987, (2.2.2),
printed pp. 156–157). The representative of a lisse sheaf `V` on the punctured trait is
`j_!F[1]` (`zeroExtendedShift`), where `F` is the Katz–Gabber canonical extension of `V` from the
source end of the phase and `j : 𝔾_m → 𝔸¹_k` is the inclusion.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- An isomorphism of lisse sheaves on the punctured trait induces an isomorphism of the
degree-zero input complexes. -/
def localFourierInputIso {V W : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)} (h : V ≅ W) :
    localFourierInput ℓ V ≅ localFourierInput ℓ W :=
  (boundedConstructible _).ι.mapIso ((lisseComplexFunctor ℓ (puncturedEnd k .zero)).mapIso h)

/-- **`j_!F[1]` represents `V`.** If the restriction of the lisse sheaf `F` on `𝔾_m` to the
punctured trait at the source end of `φ` is isomorphic to `V`, then `j_!F[1]` represents `V` at
the source end of `φ` in the perverse normalization. -/
def zeroExtendedShiftRepresentative (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)) :
    (φ : LocalFourierPhase) → (F.upperStar ℓ (puncturedEndToGm k φ.sourceEnd) ≅ V) →
      LocalFourierRepresentative ℓ (zeroExtendedShift k ℓ F) V φ
  | .zeroInfinity, h => zeroExtendedShift_originTraitIso ℓ F ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).mapIso (localFourierInputIso ℓ h))
  | .infinityZero, h => zeroExtendedShift_puncturedInfinityIso ℓ F ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (localFourierInputIso ℓ h)
  | .infinityInfinity, h => zeroExtendedShift_puncturedInfinityIso ℓ F ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (localFourierInputIso ℓ h)

variable (k)

/-- The cohomology sheaves of `j_!F[1]` are lisse on `𝔾_m`. -/
theorem isAdicLisseSheaf_gm_curveCohomologySheaf_zeroExtendedShift
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (n : ℤ) :
    IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left (zeroExtendedShift k ℓ F) n)) :=
  (isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ (fourierLine k) (gmOpen k) F
    (1 + n)).of_iso (((gmOpen k).ι)^*ᵃ[ℓ].mapIso
      (curveCohomologySheafShiftIso ℓ (fourierLine k).left
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) 1 n (1 + n) rfl)).symm

/-- **Global representatives of the local inputs** (Laumon 1987, (2.2.2), printed pp. 156–157).
The extension by zero `j_!F[1]` of the canonical extension `F` of `V` from the source end of the
phase is a bounded constructible complex on `𝔸¹_k` with perverse Weil realization and lisse
cohomology sheaves on `𝔾_m` that represents `V`. -/
theorem localFourierRepresentative : LocalFourierRepresentativeStatement.{u} := by
  intro k _ _ ℓ _ _ φ V
  obtain ⟨Φ, ⟨ε⟩, -⟩ := exists_canonicalExtensionFunctor k ℓ φ.sourceEnd
  let F := Φ.obj V
  exact ⟨zeroExtendedShift k ℓ F, zeroExtensionPerverse k ℓ (fourierLine k) (gmOpen k) F,
    isAdicLisseSheaf_gm_curveCohomologySheaf_zeroExtendedShift k ℓ F,
    ⟨zeroExtendedShiftRepresentative ℓ F V φ (ε.app V)⟩⟩

end Langlands.Henniart.Laumon
