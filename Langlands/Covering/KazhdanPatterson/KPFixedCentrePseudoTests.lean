import Langlands.Covering.KazhdanPatterson.KPFixedCentreSelection
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.TwistedPaleyWienerLeviReduction
import Langlands.BaseChange.TwistedLeviJacquetDescentProof
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerProof
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.OrbitalMeasureExistence
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Representation.Character.WeightedTest

/-! # Ordinary pseudo-coefficients for the auxiliary tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands QuotientIntegration TraceFormula
open scoped Classical

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 1300000

section Ordinary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
  [m : MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
  (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]

omit [CharZero F] in
/-- Vanishing for compatible quotient measures suffices for every regular
right-invariant measure on the centralizer quotient. -/
theorem hasVanishingNonEllipticOrbitalIntegrals_of_compatible
    {f : GeneralLinear r F → ℂ} (h : OrbitalIntegralsVanishOffElliptic μ f) :
    HasVanishingNonEllipticOrbitalIntegrals f := by
  intro x hx hn ν hreg hinv
  by_cases hν : ν = 0
  · subst ν
    exact integral_zero_measure _
  let C := glCentralizer x
  have hC : IsClosed (C : Set (GeneralLinear r F)) := by
    rw [show C = _ from glCentralizer_eq_centralizer x]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology ↥(C : Set (GeneralLinear r F)))
  let μC : Measure C := Measure.haar
  have : μC.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    have heq : (· * t) = (t * ·) := funext fun s => glCentralizer_mul_comm hx s t
    rw [heq, map_mul_left_eq_self]
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μ
  have : μC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μC
  obtain ⟨ν₀, h₀⟩ := compatibleMeasureExists C hC μ μC
  have := h₀.regular
  obtain ⟨c, _, he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient C hC μC ν ν₀ hν
    h₀.nonzero hinv h₀.right_invariant
  have hz := h x hx hn μC ν₀ h₀
  rw [he]
  unfold orbitalIntegral twistedOrbitalIntegral at hz ⊢
  rw [integral_smul_measure, hz, smul_zero]

variable {I : Type} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) (ha : ∀ i, IsAdmissible (ρ i))

/-- A family of ordinary auxiliary functions whose traces on `ρ` are the
indicators of equivalence to the indicated model. -/
def IsKPAuxiliaryPseudoFamily (χ : Subgroup.center (GeneralLinear r F) →* ℂˣ)
    (f : I → SchwartzBruhat (GeneralLinear r F)) : Prop :=
  (∀ t, IsPseudoCoefficient μ χ (ρ t) (ha t) (f t) ∧
    HasVanishingNonEllipticOrbitalIntegrals (f t)) ∧
  ∀ t i, Character.distribution μ (ρ i) (ha i) (f t) =
    if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0

/-- In a single central character one can choose such tests for any family
of irreducible square-integrable representations, including infinite families. -/
theorem exists_kpAuxiliaryPseudoFamily
    (hr : 0 < r)
    (hi : ∀ i, (ρ i).IsIrreducible) (hs : ∀ i, IsSquareIntegrable (ρ i))
    (χ : Subgroup.center (GeneralLinear r F) →* ℂˣ) (hz : ∀ i, HasCentralCharacterRep (ρ i) χ) :
    ∃ f, IsKPAuxiliaryPseudoFamily μ ρ ha χ f := by
  have hm : m = borel (GeneralLinear r F) := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  have hpw : TwistedTracePaleyWienerStatement.{0, 0, 0} :=
    TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete
      TwistedLeviPaleyWiener.twistedLeviJacquetDescent
      TwistedLeviPaleyWiener.twistedLeviDiscretePaleyWiener
  choose f hf using fun i => exists_pseudoCoefficient_properInducedCharacter_eq_zero hpw
    F r hr (W i) (ρ i) (ha i) (hi i) (hs i) χ (hz i) μ
  have hvan (i : I) : OrbitalIntegralsVanishOffElliptic μ (f i) := by
    apply orbitalIntegralsVanishOffElliptic_of_properInducedVanishing
      properInducedVanishingOrbital.{0, 0, 0} F r hr
    intro B hB X _ _ Ξ hΞ hiΞ _
    exact (hf i).2 B hB X Ξ hΞ hiΞ
  refine ⟨f, fun t => ⟨(hf t).1,
    hasVanishingNonEllipticOrbitalIntegrals_of_compatible μ (hvan t)⟩, ?_⟩
  intro t i
  split_ifs with he
  · rw [Character.distribution_eq_of_equiv μ (ha i) (ha t) he.some]
    exact (hf t).1.2.1
  · exact (hf t).1.2.2 (W i) (ρ i) (ha i) (hi i) (isTemperedRep_of_isSquareIntegrable (hs i))
      (hz i) (not_nonempty_iff.mp he)

end Ordinary

section Weights

variable {I : Type}

/-- The diagonal, symmetry and value constraints on the trace of the test
for a representation against another member of the family. -/
def IsKPPseudoWeight (w : I → I → ℂ) : Prop :=
  (∀ t, w t t = 1) ∧ (∀ t i, w t i = w i t) ∧ ∀ t i, w t i = 0 ∨ w t i = 1

/-- Traces of the ordinary tests give pseudo-coefficient weights. -/
theorem IsKPAuxiliaryPseudoFamily.weight
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    {μ : Measure (GeneralLinear r F)} [μ.IsHaarMeasure]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)} {ha : ∀ i, IsAdmissible (ρ i)}
    {χ : Subgroup.center (GeneralLinear r F) →* ℂˣ} {f : I → SchwartzBruhat (GeneralLinear r F)}
    (h : IsKPAuxiliaryPseudoFamily μ ρ ha χ f) :
    IsKPPseudoWeight (fun t i => Character.distribution μ (ρ i) (ha i) (f t)) := by
  refine ⟨fun t => (h.1 t).1.2.1, ?_, ?_⟩
  · intro t i
    have he : Nonempty ((ρ i).Equiv (ρ t)) ↔ Nonempty ((ρ t).Equiv (ρ i)) :=
      ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
    simp only [h.2 t i, h.2 i t]
    simp only [he]
  · intro t i
    simp only [h.2 t i]
    split <;> simp

/-- The two auxiliary places can be tested together with the same index. -/
theorem IsKPPseudoWeight.mul {w w' : I → I → ℂ} (h : IsKPPseudoWeight w)
    (h' : IsKPPseudoWeight w') : IsKPPseudoWeight (fun t i => w t i * w' t i) := by
  refine ⟨fun t => by simp only [h.1, h'.1, one_mul],
    fun t i => by simp only [h.2.1 t i, h'.2.1 t i], ?_⟩
  intro t i
  rcases h.2.2 t i with e | e <;> simp [e, h'.2.2 t i]

/-- Index the source by `none` and each competing summand by `some i`.
The test for a missed summand kills the source by symmetry. -/
theorem IsKPPseudoWeight.separates {w : Option I → Option I → ℂ} (h : IsKPPseudoWeight w) :
    SeparatesKPAuxiliaryTraces (fun t => w t none) (fun t i => w t (some i)) none Set.univ := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · intro i hi
    exact ((h.2.2 none (some i)).resolve_left hi).trans (h.1 none).symm
  · intro i _ hi
    refine ⟨some i, (h.2.1 _ _).trans hi, by simp [h.1], fun k => ?_⟩
    rcases h.2.2 (some i) (some k) with e | e <;> simp [e]

end Weights

end Langlands.KazhdanPatterson
