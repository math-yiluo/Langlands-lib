import Langlands.Global.GeneralLinearResidualBlockSwapLocalIntegrals
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonFourierTransport
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof

/-! # Compact Levi averaging for the local block-swap integral -/

noncomputable section

open MeasureTheory NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein.OpenCellExhaustion (mem_adicCompletionIntegers_iff_canonical)
open FiniteAdelicGL (localIntegral)
open Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.Distribution.RenardHecke (isProbabilityMeasure_haarMeasure_top)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ} (v : FinitePlace F)

local notation "Rect" => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "K" n:max => localIntegral F n v

private local instance : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩

private local instance : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

private local instance (m n : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin n) (FiniteCompletion F v)) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin n → FiniteCompletion F v))

private local instance (n : ℕ) : SecondCountableTopology (FiniteLocalGL F n v) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (FiniteCompletion F v))ᵐᵒᵖ :=
    TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop
  exact TopologicalSpace.secondCountableTopology_induced _ _
    (Units.embedProduct (Matrix (Fin n) (Fin n) (FiniteCompletion F v)))

private local instance (n : ℕ) : MeasurableSpace (K n) := borel _
private local instance (n : ℕ) : BorelSpace (K n) := ⟨rfl⟩

private local instance (n : ℕ) : SecondCountableTopology (K n) :=
  TopologicalSpace.secondCountableTopology_induced _ (FiniteLocalGL F n v) Subtype.val

private local instance (n : ℕ) : IsTopologicalGroup (K n) :=
  inferInstanceAs (IsTopologicalGroup (localIntegral F n v).toSubgroup)

private local instance (n : ℕ) : CompactSpace (K n) :=
  isCompact_iff_compactSpace.mp (FiniteAdelicGL.isCompact_localIntegral F n v)

/-- Probability Haar on the integral general linear group at a finite place. -/
def localIntegralProbabilityHaar (n : ℕ) : Measure (K n) :=
  Measure.haarMeasure ⊤

instance (n : ℕ) : (localIntegralProbabilityHaar v n).IsHaarMeasure := by
  unfold localIntegralProbabilityHaar
  infer_instance

instance (n : ℕ) : IsProbabilityMeasure (localIntegralProbabilityHaar v n) := by
  unfold localIntegralProbabilityHaar
  exact isProbabilityMeasure_haarMeasure_top

private theorem determinantNorm_localIntegral (n : ℕ) (g : K n) :
    (CompletionPadic.topologicalData v).determinantNorm n g.val = 1 := by
  obtain ⟨h, hi⟩ := (FiniteAdelicGL.mem_localIntegral F n v g.val).1 g.property
  exact Unramified.SphericalExistence.determinantNorm_eq_one_of_integral
    (CompletionPadic.padicField v) (CompletionPadic.topologicalData v) g.val
    (fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (h i j))
    (fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (hi i j))

/-- The compact target Levi acts by additive-Haar-preserving changes of matrix coordinates. -/
theorem measurePreserving_localBlockSwap_mul (a : K (t + 1)) (b : K (r + 1)) :
    MeasurePreserving (fun X : Rect => a.val.val * X * (b.val⁻¹).val)
      (localBlockSwapMeasure r t v) (localBlockSwapMeasure r t v) := by
  refine ⟨(rectangularLeftRightHomeomorph a.val b.val⁻¹).continuous.measurable, ?_⟩
  rw [padicRectangularHaarScaling (CompletionPadic.padicField v) (CompletionPadic.topologicalData v)
    (t + 1) (r + 1) (localBlockSwapMeasure r t v) a.val b.val,
    determinantNorm_localIntegral v _ a, determinantNorm_localIntegral v _ b]
  simp

/-- Average the local matrix kernel under the compact target Levi. -/
def localBlockSwapCompactAverage (f : Rect → ℂ) (X : Rect) : ℂ :=
  ∫ k : K (t + 1) × K (r + 1), f (k.1.val.val * X * (k.2.val⁻¹).val)
    ∂(localIntegralProbabilityHaar v (t + 1)).prod (localIntegralProbabilityHaar v (r + 1))

/-- Compact Levi averaging preserves integrability and the value of the block-swap integral. -/
theorem integral_localBlockSwapCompactAverage {f : Rect → ℂ} (hc : Continuous f)
    (hf : Integrable f (localBlockSwapMeasure r t v)) :
    Integrable (localBlockSwapCompactAverage v f) (localBlockSwapMeasure r t v) ∧
      ∫ X, localBlockSwapCompactAverage v f X ∂localBlockSwapMeasure r t v =
        ∫ X, f X ∂localBlockSwapMeasure r t v := by
  let ν := (localIntegralProbabilityHaar v (t + 1)).prod (localIntegralProbabilityHaar v (r + 1))
  let haar := localBlockSwapMeasure r t v
  let : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure ((localIntegralProbabilityHaar v (t + 1)).prod
      (localIntegralProbabilityHaar v (r + 1))))
  let : SigmaFinite haar := by
    change SigmaFinite (localBlockSwapMeasure r t v)
    unfold localBlockSwapMeasure
    infer_instance
  let h (k : K (t + 1) × K (r + 1)) (X : Rect) := f (k.1.val.val * X * (k.2.val⁻¹).val)
  have hA : Continuous (fun p : (K (t + 1) × K (r + 1)) × Rect => p.1.1.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hB : Continuous (fun p : (K (t + 1) × K (r + 1)) × Rect => (p.1.2.val⁻¹).val) :=
    Units.continuous_val.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv)
  have hm : AEStronglyMeasurable (Function.uncurry h) (ν.prod haar) :=
    (hc.comp ((hA.matrix_mul continuous_snd).matrix_mul hB)).aestronglyMeasurable
  have hintegral (k : K (t + 1) × K (r + 1)) (g : Rect → ℂ) :
      ∫ X, g (k.1.val.val * X * (k.2.val⁻¹).val) ∂haar = ∫ X, g X ∂haar :=
    (measurePreserving_localBlockSwap_mul v k.1 k.2).integral_comp'
      (f := (rectangularLeftRightHomeomorph k.1.val k.2.val⁻¹).toMeasurableEquiv) g
  have hnorm (k : K (t + 1) × K (r + 1)) :
      ∫ X, ‖h k X‖ ∂haar = ∫ X, ‖f X‖ ∂haar :=
    (measurePreserving_localBlockSwap_mul v k.1 k.2).integral_comp'
      (f := (rectangularLeftRightHomeomorph k.1.val k.2.val⁻¹).toMeasurableEquiv) (fun X => ‖f X‖)
  have hi : Integrable (Function.uncurry h) (ν.prod haar) := by
    refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun k => ?_, ?_⟩
    · exact (measurePreserving_localBlockSwap_mul v k.1 k.2).integrable_comp_of_integrable hf
    · change Integrable (fun k => ∫ X, ‖h k X‖ ∂haar) ν
      simp_rw [hnorm]
      exact integrable_const _
  refine ⟨hi.integral_prod_right, ?_⟩
  change ∫ X, (∫ k, h k X ∂ν) ∂haar = ∫ X, f X ∂haar
  rw [← integral_integral_swap hi]
  change ∫ k, (∫ X, f (k.1.val.val * X * (k.2.val⁻¹).val) ∂haar) ∂ν = ∫ X, f X ∂haar
  simp_rw [hintegral]
  simp [measureReal_def]

end Langlands.Global.GeneralLinearResidual
