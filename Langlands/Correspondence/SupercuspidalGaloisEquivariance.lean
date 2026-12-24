import Langlands.Correspondence.SupercuspidalCorrespondenceProof
import Langlands.Correspondence.HenniartCorrespondenceReduction
import Langlands.Correspondence.HenniartCorrespondenceRemaining
import Langlands.Correspondence.HenniartCorrespondenceInduction
import Langlands.Correspondence.HenniartCandidateGaloisEquivarianceReductionProof

/-! # Galois equivariance of the supercuspidal correspondence -/

noncomputable section

namespace Langlands.Henniart.Extension

open Langlands.Correspondence Langlands.VirtualRepresentation StableMap
open LocalFactor LocalFactor.CommonClosure Langlands.Henniart.Numerical

universe uK uW uV

/-- Henniart's rank induction, Théorème 4.2 (a) and the bijectivity in (b), holds
in every rank. -/
theorem stableCorrespondence : StableCorrespondenceStatement.{uK, uW, uV, uW} := by
  have hCE := Langlands.Henniart.candidateExistence.{uK, uW, uV, uW, uK}
  have hrec := LocalClassField.commonClosureReciprocityExistence.{uK}
  have hsys : ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uK} p) (eC : ReciprocityFamily K),
      NonabelianSystem.Exists.{uK, uW} K eC :=
    fun _ _ K eC => NonabelianSystem.exists_system K eC
  have hSC : ∀ (p : ℕ) [Fact p.Prime] (K : PadicField.{uK} p),
      ConductorExponent.SpectralConductorStatement.{uK, uW} K :=
    fun p _ K => SpectralConductor.spectralConductorRankOneReduction.{uK, uW} K
      (fun A => Ramification.Padic.finiteInertiaConductorRefinement K A)
      (SpectralConductor.commonClosureRankOneConductor p K)
  have hBHK : RankinSelberg.PairEpsilonExponentStatement.{uK, uV, 0} :=
    RankinSelberg.pairEpsilonExponentReduction
      RankinSelberg.equalRankEpsilonCharacterChange.{uK, uV, 0}
  have hC := Langlands.Conductor.supercuspidalPadicConductorExponent.{uK, uV}
  exact stableCorrespondence_of_steps (rankOneStage_of_reciprocity hCE hrec)
    (choiceIndependenceStep_of_inputs hCE
      (SupercuspidalConductor.supercuspidalEpsilonConductorFiniteness_of_pairEpsilon hBHK hC)
      hrec hsys)
    (SupercuspidalConductor.surjectivityStepReduction hCE hrec hsys
      Langlands.Henniart.numericalSurjectivity.{uK, uW, uV} hSC hBHK hC)

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- Henniart's extension map is a supercuspidal correspondence. -/
theorem isSupercuspidalCorrespondence_extensionMap :
    IsSupercuspidalCorrespondence K (extensionMap K stableCorrespondence.{uK, uW, uV}) := by
  have hCE := Langlands.Henniart.candidateExistence.{uK, uW, uV, uW, uK}
  have hrec := LocalClassField.commonClosureReciprocityExistence.{uK}
  have hSC := stableCorrespondence.{uK, uW, uV}
  have hUTI := unramifiedTwistIndependence_of_reciprocity hCE hrec
  obtain ⟨eC, heC⟩ := hrec p K K.canonicalTopologicalData
  obtain ⟨ε, hε⟩ := NonabelianSystem.exists_system.{uK, uW} K eC heC
  let e := baseReciprocityCandidate K eC
  have he : IsGeometricReciprocity K e := baseGeometricReciprocityProof K eC heC
  exact ⟨extensionMap_rankwiseBijective K hCE hSC hUTI supercuspidalUnitaryFiniteOrderTwist he,
    extensionMap_dual K hSC hUTI, e, he, extensionMap_rankOne K hCE hSC hUTI he,
    extensionMap_determinant K hSC he, extensionMap_twist K hCE hSC hUTI he,
    eC, ε, hε, baseReciprocityCandidate_spec K eC,
    extensionMap_pairFactors K hCE hSC RankinSelberg.unramifiedTwistEpsilon
      arithmeticPairUnramifiedTwist eC ε hε⟩

/-- Every supercuspidal correspondence is Henniart's extension map. -/
theorem eq_extensionMap {c : SupercuspidalMap.{uK, uW, uV} K}
    (hc : IsSupercuspidalCorrespondence K c) :
    c = extensionMap K stableCorrespondence.{uK, uW, uV} :=
  (supercuspidalCorrespondence.{uK, uW, uV} p K).unique hc
    (isSupercuspidalCorrespondence_extensionMap K)

/-- In each rank the extension map is the extension of the stable images of that rank. -/
theorem extensionMap_eq_rankExtension (n : ℕ+) (σ : IrreducibleWeilClass.{uK, uW} K n) :
    extensionMap K stableCorrespondence.{uK, uW, uV} n σ =
      rankExtension K (stableCorrespondence.{uK, uW, uV} p K n).1 σ := by
  have hUTI := unramifiedTwistIndependence_of_reciprocity
    Langlands.Henniart.candidateExistence.{uK, uW, uV, uW, uK}
    LocalClassField.commonClosureReciprocityExistence.{uK}
  obtain ⟨z, π₀, b₀, h, he⟩ :=
    rankExtensionBasis_spec K (stableCorrespondence.{uK, uW, uV} p K n).1 σ
  have h1 := sigma_extensionMap K stableCorrespondence.{uK, uW, uV} n σ
  have h2 := sigma_rankExtension K (stableCorrespondence.{uK, uW, uV} p K n).1 σ
  rw [extensionBasis_eq K _ hUTI h, ← he, ← h2] at h1
  exact eq_of_heq (Sigma.mk.inj h1).2

/-- Galois equivariance of the supercuspidal correspondence: for a cyclic step
`M/L` of prime degree and `w ∈ W_L`, the image of the conjugate `τ^w` of an
irreducible Weil class of `M` is the conjugate of the image of `τ` by the image
of `w` in `Gal(M/L)`. -/
theorem galoisConjugate_of_isSupercuspidalCorrespondence (S : CyclicPrimeStep.{uK} p)
    {c : SupercuspidalMap.{uK, uW, uV} S.top} (hc : IsSupercuspidalCorrespondence S.top c)
    (k : ℕ) (w : Weil.Local.localWeilGroup S.base)
    (τ : IrreducibleWeilClass.{uK, uW} S.top k.succPNat) :
    c k.succPNat (weilConjugate S w τ) =
      S.galoisConjugate (Weil.Local.finiteGaloisQuotient S.base S.top S.embedding S.isGalois w)
        k (c k.succPNat τ) := by
  rw [eq_extensionMap S.top hc, extensionMap_eq_rankExtension, extensionMap_eq_rankExtension]
  exact candidateGaloisEquivarianceReduction Langlands.Henniart.candidateExistence p S k _ w τ

end Langlands.Henniart.Extension
