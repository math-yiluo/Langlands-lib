import Langlands.Endoscopy.ECR.SymmetricJacquet
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Classification.SegmentQuotientJacquetFactorsProof
import Langlands.Representation.Smooth.Factorization.CyclicExtractionProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.FiniteProperties

/-! # Symmetric Jacquet modules of segment quotients -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear
universe v w
variable {n d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}

/-- A segment realizing an actual representation whose rank is already specified. -/
structure SegmentModel (D : E.TopologicalData) {n : ℕ}
    (A : letI := D.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)) where
  seg : D.Segment.{max v w,v}
  degree : seg.degree = n
  quotient : D.IsSegmentQuotient seg (degree.symm ▸ A)

namespace SegmentModel
variable {D : E.TopologicalData}
    {A : letI := D.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)}
    (L : SegmentModel.{v,w} D A)

include L in
theorem simple : letI := D.topology; A.IsIrreducible := by
  let := D.topology
  obtain ⟨Δ,rfl,h⟩ := L
  obtain ⟨_,_,hi,_⟩ := h
  exact hi

include L in
theorem finite : letI := D.topology; A.HasFiniteLength :=
  letI := D.topology
  SmoothRep.hasFiniteLength_of_isIrreducible L.simple

/-- Every nonzero ordered Jacquet module is irreducible and its block ranks are
multiples of the cuspidal rank. -/
theorem ordered (B : BlockShape n) : letI := D.topology
    Subsingleton (B.JacquetModule A.representation) ∨
      ((D.normalizedJacquet B A.representation).IsIrreducible ∧ ∀ i, L.seg.rank ∣ B.size i) := by
  let := D.topology
  obtain ⟨Δ,rfl,h⟩ := L
  rcases Classification.segmentQuotientJacquetFactors.{v,w} E D Δ A h B with
    hz | ⟨k,Γ,hdeg,σ,_,hs,_,_,_,hq,⟨e⟩⟩
  · exact Or.inl hz
  have hirr (i) : (σ i).representation.IsIrreducible :=
    (show SegmentModel.{v,w} D (σ i) from ⟨Γ i,hdeg i,hq i⟩).simple
  have hadm (i) : IsAdmissible (σ i).representation :=
    (finiteLengthAdmissibility E D).1 _ (σ i)
      (SmoothRep.hasFiniteLength_of_isIrreducible (hirr i))
  refine Or.inr ⟨CyclicExtraction.irreducible_of_equiv e.symm ?_,fun i => ⟨k i,hs i⟩⟩
  exact FiniteTensor.isIrreducible_external (fun i => (σ i).representation)
    (fun i φ => (admissibleSchur_scalarEndomorphism _ (hadm i) (hirr i) φ).exists)

variable {U : letI := D.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (J : SegmentModel.{v,w} D U) (hd : 0 < d)

/-- The middle rank zero case uses the two-block shape. -/
theorem symmetric : letI := D.topology
    Subsingleton (jacquet hd D U) ∨
      ((jacquet hd D U).IsIrreducible ∧ J.seg.rank ∣ d ∧ J.seg.rank ∣ m) := by
  let := D.topology
  rcases J.ordered (blocks hd m) with hz | ⟨hi,hs⟩
  · exact Or.inl hz
  refine Or.inr ⟨(isIrreducible_comp_continuousMulEquiv_iff _
    (continuousCoordinates hd E.Carrier m).symm).mpr hi,?_⟩
  cases m with
  | zero => exact ⟨hs (0 : Fin 2),dvd_zero _⟩
  | succ m => exact ⟨hs (0 : Fin 3),hs (1 : Fin 3)⟩

end SegmentModel
end Langlands.Endoscopy.ECR.SymmetricBlocks
