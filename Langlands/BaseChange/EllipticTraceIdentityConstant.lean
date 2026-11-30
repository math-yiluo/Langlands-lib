import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.EllipticTraceIdentityTransport
import Langlands.BaseChange.EllipticTransfer
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.TwistedCharacter
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.NormDeterminantCutoff
import Langlands.Group.GL.LocalFieldTopology

/-!
# A trace identity on elliptic test pairs for one pair of Haar measures

Scaling of the distribution characters, of compatible quotient measures and of concordance
under a change of Haar measures, and the passage from a trace identity on concordant pairs
supported in the (σ-)elliptic sets, for one pair of Haar measures, to the same identity for all
pairs of Haar measures with one nonzero constant.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange

open HarmonicAnalysis Langlands.TraceFormula Langlands.QuotientIntegration

section TestPairs

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type*} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {σ : E ≃ₐ[F] E} {l n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

open Langlands.JacquetLanglands

/-- The test pairs of the elliptic trace identity at a non-split place: `φ` supported in the
σ-elliptic set, `f` supported in the regular elliptic set with determinants in the norm image
`N(Eˣ)`, and `φ`, `f` concordant for `μF` and `μE`. -/
def IsEllipticNormTestPair (σ : E ≃ₐ[F] E) (l : ℕ) (μF : Measure (GeneralLinear n F))
    (μE : Measure (GeneralLinear n E)) (φ : GeneralLinear n E → ℂ)
    (f : GeneralLinear n F → ℂ) : Prop :=
  IsSigmaEllipticSupported σ l φ ∧ IsEllipticSupported f ∧
    (∀ g : GeneralLinear n F, f g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : E →* F)).range) ∧
    AreConcordant σ l μF μE φ f

/-- Rescaling the two Haar measures by nonzero factors and the test functions by the inverse
factors preserves the test pairs. -/
theorem IsEllipticNormTestPair.of_smul_measures {μF : Measure (GeneralLinear n F)}
    {μE : Measure (GeneralLinear n E)} {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    {φ : GeneralLinear n E → ℂ} {f : GeneralLinear n F → ℂ}
    (h : IsEllipticNormTestPair σ l (s • μF) (t • μE) φ f) :
    IsEllipticNormTestPair σ l μF μE ((t : ℂ) • φ) ((s : ℂ) • f) := by
  obtain ⟨hφ, hf, hdet, hc⟩ := h
  refine ⟨hφ.const_mul (t : ℂ), hf.const_mul (s : ℂ), fun g hg => hdet g ?_,
    areConcordant_of_smul_measures hs ht hc⟩
  exact right_ne_zero_of_mul hg

end TestPairs

section EllipticConstant

open Langlands.JacquetLanglands ConcordanceLocalization

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type*} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- Every test function supported in the σ-elliptic set is the twisted member of a test pair,
for any pair of Haar measures: elliptic transfer followed by the cutoff of the ordinary
function to the matrices whose determinant is a norm. -/
theorem exists_isEllipticNormTestPair (hσ : IsCyclicAlgebra σ l)
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear n E)) (hφ : IsSigmaEllipticSupported σ l (φ : _ → ℂ)) :
    ∃ f : SchwartzBruhat (GeneralLinear n F), IsEllipticNormTestPair σ l μF μE φ f := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear n F)› = borel _ := BorelSpace.measurable_eq
  obtain rfl : ‹MeasurableSpace (GeneralLinear n E)› = borel _ := BorelSpace.measurable_eq
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : MeasurableSpace (GeneralLinear n E) := borel _
  obtain ⟨f, hf, hc⟩ := (ellipticTransfer F E σ l n hσ μF μE inferInstance inferInstance).1 φ hφ
  let N : Set Fˣ := ((Units.map (Algebra.norm F : E →* F)).range : Set Fˣ)
  have hN : IsClopen N := isClopen_normUnitsRange (hσ.2.1 ▸ hσ.pos.ne')
  have hdet : Continuous (GeneralLinear.determinant : GeneralLinear n F → Fˣ) :=
    Matrix.GeneralLinearGroup.continuous_det
  refine ⟨cutoff (hN.preimage hdet) f, hφ, ?_, ?_, ?_⟩
  · intro g hg
    have hg' : g ∈ Function.support (cutoff (hN.preimage hdet) f) := hg
    rw [support_cutoff] at hg'
    exact hf g hg'.1
  · intro g hg
    have hg' : g ∈ Function.support (cutoff (hN.preimage hdet) f) := hg
    rw [support_cutoff] at hg'
    exact hg'.2
  · exact concordant_cutoff_ordinary hc hdet
      (fun x g => by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul])
      hN (fun δ' γ' h => ⟨GeneralLinear.determinant δ', h.norm_determinant_units_eq hσ⟩)

/-- **From one pair of Haar measures to all.** Let `π` and `τ` be admissible representations
of `GL_n(F)` and `GL_n(E)` and `A` an endomorphism of the space of `τ`. Suppose that for one
pair of Haar measures `μF₀`, `μE₀` and constants `a`, `b` with `b ≠ 0`,
`b · tr (τ(φ) ∘ A) = a · tr π(f)` for every test pair, and that `tr (τ(φ) ∘ A) ≠ 0` for some
`φ` supported in the σ-elliptic set. Then there is `c ≠ 0` with `tr (τ(φ) ∘ A) = c · tr π(f)`
for every pair of Haar measures and every test pair for them. -/
theorem exists_ellipticTraceConstant (hσ : IsCyclicAlgebra σ l)
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (τ : Representation ℂ (GeneralLinear n E) W) (hτ : IsAdmissible τ) (A : Module.End ℂ W)
    (μF₀ : Measure (GeneralLinear n F)) [μF₀.IsHaarMeasure]
    (μE₀ : Measure (GeneralLinear n E)) [μE₀.IsHaarMeasure] (a b : ℂ) (hb : b ≠ 0)
    (hid : ∀ (φ : SchwartzBruhat (GeneralLinear n E)) (f : SchwartzBruhat (GeneralLinear n F)),
      IsEllipticNormTestPair σ l μF₀ μE₀ φ f →
        b * twistedDistribution μE₀ τ hτ A φ = a * Character.distribution μF₀ π hπ f)
    (hnz : ∃ φ : SchwartzBruhat (GeneralLinear n E), IsSigmaEllipticSupported σ l (φ : _ → ℂ) ∧
      twistedDistribution μE₀ τ hτ A φ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n E)) (f : SchwartzBruhat (GeneralLinear n F)),
      IsEllipticNormTestPair σ l μF μE φ f →
        twistedDistribution μE τ hτ A φ = c * Character.distribution μF π hπ f := by
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : Module.Finite F E := hσ.1
  have := generalLinear_secondCountableTopology_of_finite F E n
  refine ⟨a / b, ?_, ?_⟩
  · intro hab
    have ha : a = 0 := by
      rcases div_eq_zero_iff.mp hab with h | h
      · exact h
      · exact absurd h hb
    obtain ⟨φ, hφ, hne⟩ := hnz
    obtain ⟨f, hpair⟩ := exists_isEllipticNormTestPair hσ μF₀ μE₀ φ hφ
    have h := hid φ f hpair
    rw [ha, zero_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact hb h
    · exact hne h
  · intro μF _ μE _ φ f hpair
    obtain ⟨s, hs, rfl⟩ := exists_eq_smul_of_isHaarMeasure μF μF₀
    obtain ⟨t, ht, rfl⟩ := exists_eq_smul_of_isHaarMeasure μE μE₀
    have h := hid ((t : ℂ) • φ) ((s : ℂ) • f) (hpair.of_smul_measures hs ht)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    rw [twistedDistribution_smul_measure, distribution_smul_measure]
    field_simp
    linear_combination h

/-- A fixed-Haar trace relation with nonzero twisted coefficient and a nonzero elliptic
trace gives the elliptic identity for every Haar normalization. -/
theorem HasEllipticTraceIdentity.of_fixedHaar (hσ : IsCyclicAlgebra σ l)
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (τ : Representation ℂ (GeneralLinear n E) W) (hτ : IsAdmissible τ)
    (A : SigmaIntertwiner σ n τ)
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure] (a b : ℂ) (hb : b ≠ 0)
    (hid : ∀ (φ : SchwartzBruhat (GeneralLinear n E)) (f : SchwartzBruhat (GeneralLinear n F)),
      IsEllipticNormTestPair σ l μF μE φ f →
        b * twistedDistribution μE τ hτ A.toLinearMap φ = a * Character.distribution μF π hπ f)
    (hnz : ∃ φ : SchwartzBruhat (GeneralLinear n E), IsSigmaEllipticSupported σ l (φ : _ → ℂ) ∧
      twistedDistribution μE τ hτ A.toLinearMap φ ≠ 0) :
    HasEllipticTraceIdentity σ l π hπ τ := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear n F)› = borel _ := BorelSpace.measurable_eq
  obtain rfl : ‹MeasurableSpace (GeneralLinear n E)› = borel _ := BorelSpace.measurable_eq
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  obtain ⟨c, hc, h⟩ := exists_ellipticTraceConstant hσ π hπ τ hτ A.toLinearMap μF μE a b hb hid hnz
  refine ⟨hτ, A, c, hc, ?_⟩
  intro μF' _ μE' _ φ f hφ hf hdet hmatch
  exact h μF' μE' φ f ⟨hφ, hf, hdet, hmatch⟩

end EllipticConstant

end Langlands.BaseChange
