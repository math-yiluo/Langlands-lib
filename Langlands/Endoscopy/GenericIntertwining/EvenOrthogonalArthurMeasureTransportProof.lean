import Langlands.Endoscopy.GenericIntertwining.ArthurMeasureScaledConjugation
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalRootConjugation
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalMovingRoots
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureTransportProof
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureStatement
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-! # Arthur's measures for quasi-split `SO_{2m+2}` under conjugation by Tits lifts -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

open ArthurMeasure EvenOrthogonalArthurMeasure EvenOrthogonal.MatrixModel LocalFactor.PadicAbelian

/-- Proof of `EvenOrthogonalArthurMeasureTransportStatement`. -/
theorem evenOrthogonalArthurMeasureTransport :
    EvenOrthogonalArthurMeasureTransportStatement.{u, v} := by
  intro p _ F m d ψ μF K _ _ _ r hr s t a x hread Q hQ Q' hQ' R R' h h' Φ Φ' hΦ
  have := LocalFieldTopology.secondCountableTopology F.Carrier
  have := LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier
    (SplitBC.size .sp (m + 1))
  have : SecondCountableTopology (points m d) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (points m d : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier))
  obtain ⟨σ, ε, hX, hprod⟩ := exists_rootVectors_conj_special hr a x.rep hread
  have hc := hprod (movingRoots F.Carrier (rootVectors m F d) Q.N Q'.N) (by
    intro hd q hq
    have hV : rootVectors m F d = fun q : roots m => rootVector m d q.1 := by
      funext q
      unfold rootVectors
      simp only [hd, ↓reduceDIte]
    obtain ⟨α, β, u, h1, hβ, huM, hu⟩ := exists_rot_mem_standardM hd s
    rw [hV] at hq ⊢
    exact movingRoots_rootPair (M := (standardParabolic F s).M) u huM h1 hβ hu Q Q' hq)
  refine arthurMeasure_lintegral_conj_of_prod μF.val.measure (rootVectors m F d)
    (factors m F d) x σ (fun q => (ε q : F.Carrier)) (fun q => (ε q).ne_zero)
    (fun q => ((PadicField.canonicalTopologicalData F).normalizedAbsUnits (ε q) : ℝ≥0)⁻¹)
    (fun q => Langlands.HarmonicAnalysis.padicScalarHaarScaling F _ μF.val.measure (ε q))
    hX h h' hc Φ Φ' ?_ hΦ
  let _ : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  exact (measurable_cosetOf_expMat (N := Q.N) Q'.closed _).aemeasurable

end Langlands.Endoscopy.GenericIntertwining
