import Langlands.Global.RankinSelberg.ComplexTwoBlockContinuation
import Langlands.Global.RankinSelberg.ComplexJacquetNonzero

/-! # The local two-block archimedean Jacquet integral over `ℂ`

This module proves `ArchimedeanTwoBlockJacquetComplexStatement`. For lists `d₁`, `d₂` of complex
characters, written as `characterList lᵢ qᵢ`, a compact profile `φ` of `U(N)` with
nonzero canonical Jacquet value at the twisted exponent of `s₀` gives the induced section
`f = inducedSection`, whose two-block Jacquet integral equals, for `Re s` large, a positive multiple
of the entire function `s ↦ W_N[φ](twistExponent q₁ q₂ s)(1)`. -/

noncomputable section

open MeasureTheory Filter
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockJacquetProof

open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (openCellHaar openCellWeyl openCellUnipotent
  jacquetIntegrand heightPower)
open ComplexTwoBlockUnipotentMeasure (columnMeasure columnsMatrix)
open ComplexTwoBlockChamberIdentity (openCell)
open ComplexTwoBlockOpenCellIdentity (sum_superdiagonal_openCellUnipotent complexScaledCharacter_neg)
open ComplexTwoBlockContinuation (integrand)

variable {r t : ℕ}

/-- The columns of a `(t + 1) × (r + 1)` matrix. -/
def columnsEquiv (r t : ℕ) : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ ≃+ (Fin (r + 1) → Fin (t + 1) → ℂ) where
  toFun Y j i := Y i j
  invFun X := columnsMatrix X
  left_inv _ := Matrix.ext fun _ _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem continuous_columnsEquiv : Continuous (columnsEquiv r t) :=
  continuous_pi fun j => continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)

theorem continuous_columnsEquiv_symm : Continuous (columnsEquiv r t).symm :=
  ComplexTwoBlockBounds.continuous_columnsMatrix

/-- Transfer of the Haar measure of the open cell to the product measure on columns. -/
theorem exists_openCellHaar_eq (μ : AdditiveHaarMeasure ℂ) :
    ∃ c : NNReal, 0 < c ∧
      (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _;
      (openCellHaar ℂ r t).map (columnsEquiv r t)) = c • columnMeasure μ r t := by
  let _ : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _
  have : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → ℂ))
  have : (openCellHaar ℂ r t).IsAddHaarMeasure := by
    unfold openCellHaar
    infer_instance
  have : ((openCellHaar ℂ r t).map (columnsEquiv r t)).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map _ (columnsEquiv r t) continuous_columnsEquiv
      continuous_columnsEquiv_symm
  refine ⟨Measure.addHaarScalarFactor ((openCellHaar ℂ r t).map (columnsEquiv r t))
    (columnMeasure μ r t), Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul _ _

/-- The columns as a measurable equivalence for the Borel σ-algebra of matrices. -/
def columnsMeasurableEquiv (r t : ℕ) :
    @MeasurableEquiv (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) (Fin (r + 1) → Fin (t + 1) → ℂ)
      (borel _) _ :=
  let _ : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _
  have : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := ⟨rfl⟩
  (Homeomorph.mk (columnsEquiv r t).toEquiv continuous_columnsEquiv
    continuous_columnsEquiv_symm).toMeasurableEquiv

/-- Integrals for the Haar measure of the open cell are multiples of integrals over the columns. -/
theorem openCellHaar_transfer (μ : AdditiveHaarMeasure ℂ) {c₀ : NNReal}
    (hmap : (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _;
      (openCellHaar ℂ r t).map (columnsEquiv r t)) = c₀ • columnMeasure μ r t)
    {G : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ → ℂ}
    (hG : Integrable (fun X => G (columnsMatrix X)) (columnMeasure μ r t)) :
    (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _;
      Integrable G (openCellHaar ℂ r t)) ∧
    (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _;
      ∫ Y, G Y ∂(openCellHaar ℂ r t)) = (c₀ : ℂ) * ∫ X, G (columnsMatrix X) ∂(columnMeasure μ r t) := by
  let _ : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) := borel _
  set e := columnsMeasurableEquiv r t
  have hmap' : (openCellHaar ℂ r t).map e = c₀ • columnMeasure μ r t := hmap
  have hGe : G = (fun X => G (columnsMatrix X)) ∘ e := by
    funext Y
    exact congrArg G (e.symm_apply_apply Y).symm
  constructor
  · rw [hGe, ← integrable_map_equiv e, hmap']
    exact hG.smul_measure_nnreal
  · have h1 : ∫ Y, G Y ∂(openCellHaar ℂ r t) =
        ∫ Y, (fun X => G (columnsMatrix X)) (e Y) ∂(openCellHaar ℂ r t) := by
      congr 1
    rw [h1, ← integral_map_equiv e (fun X => G (columnsMatrix X)), hmap', integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]

variable (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
  {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ}
  (hφ : ComplexCompactProfileFamily.IsCompactProfile (ComplexTwoBlockLeviIwasawa.join l₁ l₂) φ)

theorem jacquetIntegrand_columnsMatrix (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) (s : ℂ)
    (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    jacquetIntegrand ℂ r t (fun x => (complexScaledCharacter a).complex x)
        (ComplexTwoBlockSection.inducedSection μ a hφ q₁ q₂) s (columnsMatrix X) =
      integrand μ a hφ q₁ q₂ s X := by
  have hsum : ∑ i : Fin (r + t + 1), ((openCellUnipotent ℂ r t (columnsMatrix X) :
      Langlands.GeneralLinear (r + t + 2) ℂ) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)
        i.castSucc i.succ = X 0 (Fin.last t) :=
    sum_superdiagonal_openCellUnipotent (columnsMatrix X)
  unfold jacquetIntegrand integrand
  simp only
  rw [hsum, complexScaledCharacter_neg]
  rfl

theorem differentiable_twistExponent_right (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ) :
    Differentiable ℂ (fun s => ComplexTwoBlockStandard.twistExponent q₁ q₂ s) := by
  refine differentiable_pi.2 fun p => ?_
  obtain ⟨p, rfl⟩ := (Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell.blockEquiv r t).surjective p
  rcases p with i | j
  · simp only [ComplexTwoBlockStandard.twistExponent, ComplexTwoBlockLeviIwasawa.join_inl]
    exact (differentiable_const _).add ((differentiable_id.mul_const _).div_const _)
  · simp only [ComplexTwoBlockStandard.twistExponent, ComplexTwoBlockLeviIwasawa.join_inr]
    exact (differentiable_const _).sub ((differentiable_id.mul_const _).div_const _)

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockJacquetProof

namespace Langlands.Global

open MeasureTheory
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (ComplexCharacterData complexScaledCharacter complexStandardMeasure)
open CuspidalPairEisenstein.LocalJacquet
open RankinSelbergGlobal
open RankinSelbergGlobal.ComplexCompactProfileFamily (characterList compactRestriction
  compactRestriction_isCompactProfile standardSection_compactRestriction)
open RankinSelbergGlobal.ComplexJacquetContinuation (canonicalJacquetFamily canonicalJacquetFamily_properties
  complexJacquetNonzero)
open RankinSelbergGlobal.ComplexTwoBlockJacquetProof

/-- The character list of weights and exponents read off a list of complex characters. -/
theorem characterList_get {n : ℕ} (d : List ComplexCharacterData) (h : d.length = n) :
    characterList (fun i : Fin n => (d.get (Fin.cast h.symm i)).weight)
      (fun i : Fin n => (d.get (Fin.cast h.symm i)).exponent) = d := by
  subst h
  unfold characterList
  simp only [Langlands.Archimedean.characterOfParams_eta, Fin.cast_eq_self]
  exact List.ofFn_get d

/-- **The local two-block archimedean Jacquet integral over `ℂ`.** -/
theorem archimedeanTwoBlockJacquetComplex : ArchimedeanTwoBlockJacquetComplexStatement := by
  intro r t d₁ d₂ h₁ h₂ a s₀
  let μ : AdditiveHaarMeasure ℂ := complexStandardMeasure
  let l₁ : Fin (r + 1) → ℤ := fun i => (d₁.get (Fin.cast h₁.symm i)).weight
  let q₁ : Fin (r + 1) → ℂ := fun i => (d₁.get (Fin.cast h₁.symm i)).exponent
  let l₂ : Fin (t + 1) → ℤ := fun i => (d₂.get (Fin.cast h₂.symm i)).weight
  let q₂ : Fin (t + 1) → ℂ := fun i => (d₂.get (Fin.cast h₂.symm i)).exponent
  have hd₁ : characterList l₁ q₁ = d₁ := characterList_get d₁ h₁
  have hd₂ : characterList l₂ q₂ = d₂ := characterList_get d₂ h₂
  obtain ⟨f₀, hf₀⟩ := complexJacquetNonzero (r + t + 1) μ (-a) (ComplexTwoBlockLeviIwasawa.join l₁ l₂)
    (ComplexTwoBlockStandard.twistExponent q₁ q₂ s₀)
  set φ := compactRestriction f₀.1
  have hφ : ComplexCompactProfileFamily.IsCompactProfile (ComplexTwoBlockLeviIwasawa.join l₁ l₂) φ :=
    compactRestriction_isCompactProfile f₀.2
  have hW₀ : canonicalJacquetFamily (r := r + t + 1) μ (-a) (ComplexTwoBlockLeviIwasawa.join l₁ l₂) φ hφ
      (ComplexTwoBlockStandard.twistExponent q₁ q₂ s₀) 1 ≠ 0 := by
    rw [ComplexTwoBlockProfiles.canonicalJacquetFamily_eq_continuedJacquet]
    have hvec : ComplexTwoBlockProfiles.standardVector (ComplexTwoBlockLeviIwasawa.join l₁ l₂)
        (ComplexTwoBlockStandard.twistExponent q₁ q₂ s₀) hφ = f₀ :=
      Subtype.ext (standardSection_compactRestriction f₀.2)
    rw [hvec]
    exact hf₀
  obtain ⟨c₀, hc₀, hmap⟩ := exists_openCellHaar_eq (r := r) (t := t) μ
  obtain ⟨σ, hσ⟩ := ComplexTwoBlockContinuation.continuation μ a hφ q₁ q₂
  have hdiff : Differentiable ℂ (fun s => (c₀ : ℂ) *
      canonicalJacquetFamily (r := r + t + 1) μ (-a) (ComplexTwoBlockLeviIwasawa.join l₁ l₂) φ hφ
        (ComplexTwoBlockStandard.twistExponent q₁ q₂ s) 1) :=
    (((canonicalJacquetFamily_properties (r := r + t + 1) μ (-a) (ComplexTwoBlockLeviIwasawa.join l₁ l₂)
      φ hφ).2.1 1).comp (differentiable_twistExponent_right q₁ q₂)).const_mul _
  refine ⟨ComplexTwoBlockSection.inducedSection μ a hφ q₁ q₂, ?_, _,
    fun z _ => (hdiff.analyticAt z).meromorphicAt, hdiff.analyticAt s₀,
    mul_ne_zero (by exact_mod_cast hc₀.ne') hW₀, σ, fun s hs => ?_⟩
  · rw [← hd₁, ← hd₂]
    exact ComplexTwoBlockSection.isInducedSection μ a hφ q₁ q₂
  · obtain ⟨hint, heq⟩ := hσ s hs
    have hG : Integrable (fun X => jacquetIntegrand ℂ r t (fun x => (complexScaledCharacter a).complex x)
        (ComplexTwoBlockSection.inducedSection μ a hφ q₁ q₂) s (ComplexTwoBlockUnipotentMeasure.columnsMatrix X))
        (ComplexTwoBlockUnipotentMeasure.columnMeasure μ r t) := by
      simp only [jacquetIntegrand_columnsMatrix]
      exact hint
    obtain ⟨hI, hE⟩ := openCellHaar_transfer μ hmap hG
    refine ⟨hI, ?_⟩
    rw [hE, heq]
    simp only [jacquetIntegrand_columnsMatrix]

end Langlands.Global
