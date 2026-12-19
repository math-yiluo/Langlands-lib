import Langlands.Endoscopy.GenericIntertwining.ExtensionLambda
import Langlands.LocalFactor.NonabelianScalingProof
import Langlands.LocalFactor.NonabelianRankOneScaling

/-! # The character in the extension constant of the local coefficient -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory HarmonicAnalysis LocalFactor LocalFactor.CommonClosure
open LocalFactor.CommonClosureSpectral LocalFactor.NonabelianSystem VirtualRepresentation

universe u v

section Fourier

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [MeasurableSpace K] [BorelSpace K] [LocallyCompactSpace K] [T2Space K]
  [TotallyDisconnectedSpace K]

/-- Replacing the character by its conjugate reflects the Fourier transform.
In the second integral the two reflections cancel by Haar invariance. -/
theorem selfDual_neg {ψ : UnitaryAdditiveCharacter K} {μ : AdditiveHaarMeasure K}
    (h : HarmonicAnalysis.IsSelfDual ψ μ) : HarmonicAnalysis.IsSelfDual (ψ.scale (-1)) μ := by
  intro f
  have hc (x : K) : (ψ.scale (-1)).complex x = ψ.complex (-x) := by
    change (ψ ((↑(-1 : Kˣ) : K) * x) : ℂ) = _
    rw [Units.val_neg, Units.val_one, neg_one_mul]
    rfl
  have hf (x : K) : fourierTransform (ψ.scale (-1)) μ f x = fourierTransform ψ μ f (-x) := by
    change fourierIntegral (ψ.scale (-1)) μ f x = fourierIntegral ψ μ f (-x)
    simp only [fourierIntegral, hc, mul_neg]
  constructor
  · intro y
    have hi := (Measure.measurePreserving_neg μ.measure).integrable_comp_of_integrable ((h f).1 y)
    simpa only [hc, hf, Function.comp_def, neg_mul] using hi
  · intro y
    refine Eq.trans ?_ ((h f).2 y)
    unfold fourierIntegral
    rw [← integral_neg_eq_self (fun x => ψ.complex (x * y) * fourierTransform ψ μ f x) μ.measure]
    simp only [hc, hf, neg_mul]

end Fourier

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- Conjugation on unitary additive characters, expressed by scaling by `-1`. -/
def oppositeCharacter (E : Extension F) (ψ : AdditiveCharacter F E) : AdditiveCharacter F E := by
  letI := (fieldData F E).topology
  letI := (fieldData F E).valuativeRel
  letI := (fieldData F E).localField
  exact ψ.scale (-1)

theorem oppositeCharacter_apply (E : Extension F) (ψ : AdditiveCharacter F E) (x : E.field) :
    oppositeCharacter F E ψ x = ψ (-x) := by
  change ψ ((↑(-1 : E.fieldˣ) : E.field) * x) = _
  rw [Units.val_neg, Units.val_one, neg_one_mul]

theorem trace_oppositeCharacter (E L : Extension F) (h : E.field ≤ L.field)
    (ψ : AdditiveCharacter F E) :
    traceCharacter F E L h (oppositeCharacter F E ψ) =
      oppositeCharacter F L (traceCharacter F E L h ψ) := by
  let := (fieldData F L).topology
  apply UnitaryAdditiveCharacter.ext
  intro x
  rw [traceCharacter_apply, oppositeCharacter_apply, oppositeCharacter_apply,
    traceCharacter_apply, map_neg _ x]

/-- The same measure is self-dual for the conjugate character. -/
def oppositeMeasure (E : Extension F) (ψ : AdditiveCharacter F E)
    (μ : SelfDualMeasure F E ψ) : SelfDualMeasure F E (oppositeCharacter F E ψ) :=
  ⟨μ.val, by
    let := (fieldData F E).topology
    let := (fieldData F E).valuativeRel
    let := (fieldData F E).localField
    let := (fieldData F E).fieldT2
    let : NonarchimedeanRing E.field := by
      convert! ValuativeRel.nonarchimedeanRing E.field
      exact (ValuativeRel.valuation E.field).toTopologicalSpace_eq
    let : MeasurableSpace E.field := borel E.field
    let : BorelSpace E.field := ⟨rfl⟩
    exact selfDual_neg μ.property⟩

/-- The same measure upstairs, with the conjugate character pulled up by trace. -/
def oppositeTraceMeasure (E L : Extension F) (h : E.field ≤ L.field) (ψ : AdditiveCharacter F E)
    (ν : SelfDualMeasure F L (traceCharacter F E L h ψ)) :
    SelfDualMeasure F L (traceCharacter F E L h (oppositeCharacter F E ψ)) :=
  ⟨ν.val, by rw [trace_oppositeCharacter]; exact (oppositeMeasure F L _ ν).property⟩

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)

include hε in
theorem epsilon_neg (E : Extension F) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1) (x : Virtual.{u,v} F E) :
    ε E (oppositeCharacter F E ψ) μ x =
      ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E) x w * ε E ψ μ x := by
  have h1 : (fieldData F E).normalizedAbs ((↑(-1 : E.fieldˣ) : E.field)) = 1 := by
    rw [Units.val_neg, Units.val_one]
    have ht := (fieldData F E).normalizedAbs_mul (-1) (-1)
    rw [neg_one_mul, neg_neg, (fieldData F E).normalizedAbs_one] at ht
    nlinarith [(fieldData F E).normalizedAbs_nonneg (-1)]
  apply Units.ext
  have hz := additiveCharacterScaling F e ε hε E ψ μ (-1) w hw x
  rw [h1, Complex.ofReal_one, one_zpow, mul_one] at hz
  exact hz

/-- The precise determinant discrepancy between the conjugate and original
extension constants. The denominator is a trivial line upstairs. -/
theorem extensionLambda.opposite (E L : Extension F) (h : E.field ≤ L.field)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (ν : SelfDualMeasure F L (traceCharacter F E L h ψ))
    (hc : Inductive.SystemInductionCorrectionStatement.{u,v} F)
    (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1) :
    extensionLambda F e ε hε E L h (oppositeCharacter F E ψ)
      (oppositeMeasure F E ψ μ) (oppositeTraceMeasure F E L h ψ ν) =
    ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
      (induce F E L h (trivialLine.{u,v} F L)) w * extensionLambda F e ε hε E L h ψ μ ν := by
  obtain ⟨v, hv⟩ := exists_reciprocityUnits_eq F e L (-1)
  rw [extensionLambda.eq_ratio F e ε hε E L h _ _ _ hc,
    extensionLambda.eq_ratio F e ε hε E L h ψ μ ν hc]
  simp only [oppositeTraceMeasure, oppositeMeasure, trace_oppositeCharacter,
    epsilon_neg F e ε hε E ψ μ.val w hw,
    epsilon_neg F e ε hε L _ ν.val v hv, mul_assoc]
  have ht : ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F L)
      (trivialLine.{u,v} F L) v = 1 := by
    unfold trivialLine ContinuousPredicate
    rw [ExactGrothendieckGroup.determinantCharacter_characterClass]
    rfl
  rw [ht, one_mul]

end Langlands.Endoscopy.GenericIntertwining
