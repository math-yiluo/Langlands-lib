import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.BaseChange.SigmaEllipticParabolicSupport
import Langlands.BaseChange.SigmaInducedEllipticVanishingStatement
import Langlands.BaseChange.TwistedCharacter.EquivariantLine
import Langlands.BaseChange.TwistedCharacter.InducedVanishing
import Langlands.BaseChange.TwistedCharacter.SemidirectReduction
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Twisted traces of σ-stable proper inductions on the σ-elliptic locus -/

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v uW

/-- An irreducible admissible σ-stable proper induction has zero twisted trace
on every σ-elliptically supported test function. -/
theorem sigmaInducedEllipticVanishing : SigmaInducedEllipticVanishingStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let : Module.Finite F E := hE.1
  let := generalLinear_t2Space_of_finite F E n
  let := generalLinear_locallyCompactSpace_of_finite F E n
  let := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  let : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  intro W _ _ τ hτ hτirr B hB X _ _ Ξ _ ⟨BΞ⟩ ⟨e⟩ A μ _ φ hφ
  let : CompactSpace (Induction.LeftQuotient (B.parabolic E)) :=
    AllField.Parabolic.parabolicQuotientCompact E (LocalFieldData.ofInstances E) B
  let θ := entrywiseAut σ n
  let ρ := Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))
  let Aρ := TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ
  have hρ : IsAdmissible ρ := isAdmissible_of_equiv e hτ
  have hρirr : ρ.IsIrreducible := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hτirr
  obtain ⟨a, ha⟩ := exists_twistedDistribution_eq_smul_of_equiv μ θ hρ hρirr hτ e.symm Aρ A
  have hzero : twistedDistribution μ ρ hρ Aρ.toLinearMap φ = 0 := by
    refine twistedDistribution_smoothInduced_eq_zero_of_vanishes_on_twistedConjugates
      μ θ (continuous_entrywiseAut_of_isModuleTopology σ n)
      (TwistedPaleyWiener.continuous_entrywiseAut_symm σ n)
      hE.pos (entrywiseAut_pow_eq_one σ hE.pow_eq_one n)
      (B.parabolic E) (entrywiseAut_mem_parabolic_iff σ B) (B.leviProjection E)
      (leviAut σ B) (leviProjection_entrywiseAut σ B) Ξ BΞ hρ φ ?_
    intro x p
    by_contra hne
    exact not_isSigmaElliptic_twistedConj_parabolic hE B hB x p (hφ _ hne)
  rw [ha, LinearMap.smul_apply, hzero, smul_zero]

end Langlands.BaseChange
