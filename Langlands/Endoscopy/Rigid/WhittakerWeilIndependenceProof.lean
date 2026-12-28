import Langlands.Endoscopy.Rigid.WeilSpecializationStatement
import Langlands.Endoscopy.Rigid.IntrinsicIndependenceProof
import Langlands.Endoscopy.Rigid.WhittakerFactorInverse
import Langlands.Endoscopy.Rigid.WhittakerWeilTrivialProof

/-! # Independence of (5.10) on strongly regular matching pairs

(5.10) for the refined element `ṡ` is (5.1) for `ṡ⁻¹` (`isRigidFactorValue'_iff_inv`). The case
of the trivial rigid inner twist gives `IsRigidStableFactor` for `ṡ⁻¹`. The same pinnings
realize the inverse datum, so intrinsic independence for (5.1) applies to `ṡ⁻¹`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- Pointwise equality with the canonical nonarchimedean invariant gives a local invariant. -/
private theorem isLocalInvariant_of_eq_invariant {F K : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) :
    IsLocalInvariant F K inv := by
  rw [show inv = Langlands.GaloisCohomology.Local.invariant F K from funext hinv]
  exact IsLocalInvariant.nonarchimedean _ _ inferInstance inferInstance

/-- Intrinsic independence and the trivial-twist specialization imply independence of (5.10)
for the given pinned Weil data and strongly regular matching pair. -/
theorem rigidWhittakerWeilIndependence_of (hI : RigidFactorIntrinsicIndependenceStatement.{u})
    (hT : RigidWhittakerWeilTrivialStatement.{u}) : RigidWhittakerWeilIndependenceStatement.{u} := by
  intro hchoice F K _ _ _ _ _ _ _ _ _ inv hinv W hW iotaT hiotaT hsurj WF _ _ L D q
    XG _ _ hXG dG jG xG XH _ _ _ hXH dH jH xH ℓ ζ s a₀ _ _ dsc pair art s₀ sH v
    hp hq hart D' ε Δ hε hΔ t gH δ' w w' hmatch hw hw'
  have hp' := hp.of_inverseDatum hΔ.1
  have hst : IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ Δ :=
    isRigidStableFactor_inv_iff.mpr
      (hT hchoice F K inv hinv W hW iotaT hiotaT hsurj WF L D q XG hXG dG jG xG
        XH hXH dH jH xH ℓ ζ s a₀ dsc pair art s₀ sH v hp hq hart D' ε Δ hε hΔ)
  exact hI F K inv (isLocalInvariant_of_eq_invariant hinv) W hW iotaT hiotaT hsurj
    WF L D' q XG hXG dG jG xG XH hXH dH jH xH ℓ ζ s⁻¹ s₀ sH hp' Δ hst t gH δ' w w' hmatch
    (isRigidFactorValue'_iff_inv.mp hw) (isRigidFactorValue'_iff_inv.mp hw')

/-- The value of (5.10) is independent of the witness at a strongly regular matching pair. -/
theorem rigidWhittakerWeilIndependence : RigidWhittakerWeilIndependenceStatement.{u} :=
  rigidWhittakerWeilIndependence_of rigidFactorIntrinsicIndependence rigidWhittakerWeilTrivial

end Langlands.Endoscopy.Rigid
