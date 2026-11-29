import Langlands.BaseChange.EllipticLocusClopen
import Langlands.BaseChange.InducedCharacterFormulaFromTwisted
import Langlands.BaseChange.SplitMatchingUnitPadding
import Langlands.BaseChange.SplitTensorCuspForm
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement
import Langlands.Representation.Smooth.Schur.Proof

/-! # Matched auxiliary tests for a split supercuspidal factor -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis Langlands.JacquetLanglands

universe uF uV

section Tensor

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n m : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [MeasurableSpace (GeneralLinear n (Fin (m + 1) → F))]

/-- An actual split tensor test matching the lower test and having that test as its
first factor and its ordered convolution. -/
structure SplitMatchedTensor (μF : Measure (GeneralLinear n F)) [IsFiniteMeasureOnCompacts μF]
    (μE : Measure (GeneralLinear n (Fin (m + 1) → F))) (f : SchwartzBruhat (GeneralLinear n F))
    [BorelSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n (Fin (m + 1) → F))] where
  factors : Fin (m + 1) → SchwartzBruhat (GeneralLinear n F)
  test : SchwartzBruhat (GeneralLinear n (Fin (m + 1) → F))
  first_factor : factors 0 = f
  test_apply : ∀ g, test g = splitTensor (fun i => (factors i : GeneralLinear n F → ℂ)) g
  convolution_eq : convolutionProduct μF factors = f
  concordant : AreConcordant (splitCyclicShift F (m + 1)) (m + 1) μF μE test f
  cuspidal : HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) →
    HasVanishingConstantTerms (test : GeneralLinear n (Fin (m + 1) → F) → ℂ)
  elliptic : IsEllipticSupported (f : GeneralLinear n F → ℂ) →
    IsSigmaEllipticSupported (splitCyclicShift F (m + 1)) (m + 1) test

end Tensor

private def paddedSplitMatchedTensor
    (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n m : ℕ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : MeasurableSpace (GeneralLinear n (Fin (m + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI : BorelSpace (GeneralLinear n (Fin (m + 1) → F)) := ⟨rfl⟩
    ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n (Fin (m + 1) → F))) [μE.IsHaarMeasure],
      IsSplitProductHaar μF μE →
      ∀ f : SchwartzBruhat (GeneralLinear n F), SplitMatchedTensor μF μE f := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : MeasurableSpace (GeneralLinear n (Fin (m + 1) → F)) := borel _
  let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : BorelSpace (GeneralLinear n (Fin (m + 1) → F)) := ⟨rfl⟩
  intro μF _ μE _ hμ f
  let key := splitMatchingUnitPadding F n m μF μE hμ f
  let ψ := key.choose
  obtain ⟨hfirst, hconv, hcon, hell⟩ := key.choose_spec
  let htest := splitTensorCuspForm F n (m + 1) ψ
  refine ⟨ψ, ⟨_, htest.1⟩, hfirst, fun _ => rfl, hconv, hcon, ?_, hell⟩
  intro hf
  exact htest.2 0 ((show ψ 0 = f from hfirst).symm ▸ hf)

/-- A split supercuspidal factor admits a matched cusp-form test with lower trace one.
Elliptic nonvanishing for the ordinary representation gives a second split matched
pair supported on the regular elliptic loci and of nonzero lower trace. -/
def SplitSupercuspidalAuxiliaryTestsStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n m : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : MeasurableSpace (GeneralLinear n (Fin (m + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI : BorelSpace (GeneralLinear n (Fin (m + 1) → F)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n (Fin (m + 1) → F))) [μE.IsHaarMeasure],
      IsSplitProductHaar μF μE →
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : GeneralLinear.IsSupercuspidal ρ),
        ρ.IsIrreducible →
        (∃ f : SchwartzBruhat (GeneralLinear n F),
          Nonempty (SplitMatchedTensor μF μE f) ∧
            HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
            Character.distribution μF ρ hρ.1 f = 1) ∧
        (∀ [CharZero F], TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uV} →
          ∃ f : SchwartzBruhat (GeneralLinear n F),
            Nonempty (SplitMatchedTensor μF μE f) ∧
              IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
              Character.distribution μF ρ hρ.1 f ≠ 0)

/-- Use a cut-off coefficient for the cuspidal factor and specialize elliptic
nonvanishing to degree one for the elliptic factor. -/
theorem splitSupercuspidalAuxiliaryTests : SplitSupercuspidalAuxiliaryTestsStatement.{uF, uV} := by
  intro F _ _ _ _ n m hn μF _ μE _ hμ V _ _ ρ hρ hI
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := LocalFieldTopology.generalLinear_secondCountableTopology F n
  constructor
  · obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter ρ hρ.1 hI
    obtain ⟨f, hcusp, htrace, -⟩ :=
      SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient.{uF, uV, uV} μF hn ρ hρ hI hχ
    exact ⟨f, ⟨paddedSplitMatchedTensor F n m μF μE hμ f⟩, hcusp, htrace⟩
  · intro _ H
    obtain ⟨f, hell, htrace⟩ := H F F (1 : F ≃ₐ[F] F) 1 n isCyclicAlgebra_one hn
      ρ hρ hI (oneSigmaIntertwiner n ρ) μF
    rw [show (oneSigmaIntertwiner n ρ).toLinearMap = (1 : Module.End ℂ V) from rfl,
      twistedDistribution_one] at htrace
    refine ⟨f, ⟨paddedSplitMatchedTensor F n m μF μE hμ f⟩, ?_, htrace⟩
    intro δ hδ
    obtain ⟨γ, ⟨x, hx⟩, hγ⟩ := hell δ hδ
    have hbase : baseChange F F n γ = γ := by
      ext i j
      simp [baseChange_apply_apply]
    rw [cyclicNorm_succ, cyclicNorm_zero, pow_zero, entrywiseAut_one_apply, one_mul, hbase] at hx
    exact (isRegularElliptic_conj_iff x δ).mp (hx.symm ▸ hγ)

end Langlands.BaseChange
