import Langlands.Endoscopy.LieTrace.ConeLocal
import Langlands.Endoscopy.LieTrace.ConicHoweProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Extension and uniqueness across the triple cone -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter Set MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LieAlgebra ConicGerm

/-- The integrable defect and homogeneous cases use the same rank induction,
with Haar and zero reference measures respectively. -/
theorem coneExtension : ConeExtensionStatement := by
  intro F _ _ _ _ _ Y _ _ _ _ _ _ _ _ dY hr hZ hd t ht c hc D hD E
  have := HarmonicAnalysis.t2Space_of_finiteDimensional F Y
  have := HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F Y
  have := HarmonicAnalysis.secondCountableTopology_of_finiteDimensional F Y
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : HasTrivialRadical F Y := ⟨hr.radical_eq_center.trans hZ⟩
  have heq (f : SchwartzBruhat Y) : D (scalarDilation (t ^ 2) f) = E f + c * D f := by
    change _ = (D (scalarDilation (t ^ 2) f) - c * D f) + c * D f
    rw [sub_add_cancel]
  constructor
  · intro hout hE
    exact Cone.all_points dY.measure dY.measure (.inl rfl) hd t ht c hc D E hD hE heq hout
  · intro hs hE
    apply Cone.zero_of_density
    refine Cone.all_points dY.measure 0 (.inr rfl) hd t ht c hc D E hD ?_ heq ?_
    · intro y
      refine ⟨univ, isOpen_univ, mem_univ y, 0, integrable_zero _ _ _, fun f _ => ?_⟩
      simp [hE]
    · intro y hy
      have hclosed := ConicHowe.isClosed_tripleCone F Y
      refine ⟨(tripleCone Y)ᶜ, hclosed.isOpen_compl, hy, 0, integrable_zero _ _ _, fun f hf => ?_⟩
      rw [hs f (fun x hx => by_contra fun h => hf h hx), integral_zero_measure]

end Langlands.Endoscopy.LieTrace
