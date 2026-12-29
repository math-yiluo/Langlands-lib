import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurMeasureStatement
import Langlands.Endoscopy.GenericIntertwining.ArthurMeasureScaledConjugation
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalMovingRoots
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureTransportProof
import Langlands.Endoscopy.Classical.TitsEvenFullTopology
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-! # Arthur's measures for `O_{2m+2}` under conjugation by Tits lifts

Proof of `FullOrthogonalArthurMeasureTransportStatement`: conjugation by a Weyl lift of the
full orthogonal group `ClassicalTits.Even.fullPoints m d` whose representative reads as the
Tits matrix of a signed permutation carries `fullOrthogonalArthurMeasure F m d μF Q Q'` to the
measure of the conjugate pair.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

open ArthurMeasure EvenOrthogonalArthurMeasure ClassicalTits.Even

/-- Proof of `FullOrthogonalArthurMeasureTransportStatement`. -/
theorem fullOrthogonalArthurMeasureTransport :
    FullOrthogonalArthurMeasureTransportStatement.{u, v} := by
  intro hf p _ F m d ψ μF K _ _ _ r hr s t a x hread Q hQ Q' hQ' R R' h h' Φ Φ' hΦ
  have := LocalFieldTopology.secondCountableTopology F.Carrier
  have := LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier
    (SplitBC.size .sp (m + 1))
  have : SecondCountableTopology (fullPoints m d) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (fullPoints m d : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier))
  obtain ⟨σ, ε, hX, hprod⟩ := exists_rootVectors_conj_full hr a x.rep hread
  have hc := hprod (movingRoots F.Carrier (rootVectors m F d) Q.N Q'.N) (by
    intro hd q hq
    have hV : rootVectors m F d = fun q : roots m => rootVector m d q.1 := by
      funext q
      unfold rootVectors
      rw [dite_cond_eq_false (eq_false hd)]
    obtain ⟨α, β, u, h1, hβ, huM, hu⟩ := exists_rot_mem_fullM hd s
    rw [hV] at hq ⊢
    exact movingRoots_rootPair (M := (fullParabolic hf F s).M) u huM h1 hβ hu Q Q' hq)
  refine arthurMeasure_lintegral_conj_of_prod μF.val.measure (rootVectors m F d)
    (factors m F d) x σ (fun q => (ε q : F.Carrier)) (fun q => (ε q).ne_zero)
    (fun q => ((PadicField.canonicalTopologicalData F).normalizedAbsUnits (ε q) : ℝ≥0)⁻¹)
    (fun q => Langlands.HarmonicAnalysis.padicScalarHaarScaling F _ μF.val.measure (ε q))
    hX h h' hc Φ Φ' ?_ hΦ
  let _ : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  exact (measurable_cosetOf_expMat (N := Q.N) Q'.closed _).aemeasurable

end Langlands.Endoscopy.GenericIntertwining
