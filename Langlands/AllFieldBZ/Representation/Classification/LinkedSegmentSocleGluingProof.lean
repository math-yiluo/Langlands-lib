import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleGluingStatement
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductStructureProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentPrecedenceTruncation
import Langlands.AllFieldBZ.Representation.Classification.AdjacentUnlinkedSegmentSocleSwap
import Langlands.Representation.Classification.LinkedSegmentSocleGluingProof

/-! Jordan–Hölder transfer for the two orders of a linked pair over a local field. -/

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.LinkedSegmentSocleGluingProof (exists_lengthTwo_transfer
  exists_injective_gradedRepresentation_zero)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The two-step filtration of the reverse product gives the forward
filtration by equality of Jordan–Hölder factors. -/
theorem linkedSegmentSocleGluing_of_reverseProductStructure
    (h46 : LinkedSegmentSocleReverseProductStructure.{uF,uV} F T) :
    LinkedSegmentSocleGluingStatement.{uF,uV} F T := by
  let _ := T.topology
  intro n d h₂ hsoc hprec σ
  have hσ0 : σ ⟨0, by change 0 < d.length; omega⟩ = ⟨1, by change 1 < d.length; omega⟩ :=
    Equiv.swap_apply_left _ _
  have hσ1 : σ ⟨1, by change 1 < d.length; omega⟩ = ⟨0, by change 0 < d.length; omega⟩ :=
    Equiv.swap_apply_right _ _
  have hprecσ : ((d.permute σ).segments ⟨1, by change 1 < d.length; omega⟩).Precedes
      ((d.permute σ).segments ⟨0, by change 0 < d.length; omega⟩) := by
    change (d.segments (σ ⟨1, _⟩)).Precedes (d.segments (σ ⟨0, _⟩))
    rw [hσ0, hσ1]
    exact hprec
  obtain ⟨U, I, e, hrep, hseg, hesoc, _, s', hs', ⟨h1⟩, _, _⟩ :=
    h46 n (d.permute σ) h₂ (hsoc.permute σ) hprecσ
  have hrep' : (d.segments (σ ⟨0, by change 0 < d.length; omega⟩)).IsUnionIntersectionReplacement
      (d.segments (σ ⟨1, by change 1 < d.length; omega⟩)) U I := hrep
  rw [hσ0, hσ1] at hrep'
  have hreplacement : (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨1, by omega⟩) U I :=
    Segment.IsUnionIntersectionReplacement.symm hrep'
  have hn : 0 < n := by
    rw [← d.degree_sum]
    exact Finset.sum_pos (fun i _ => (d.segments i).degree_pos)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨s, i, j, hij, ⟨a⟩, ⟨b⟩⟩ :=
    exists_lengthTwo_transfer (sameFactors_swap_two T hn d h₂ hsoc) s' hs'
  obtain ⟨f, hf⟩ := exists_injective_gradedRepresentation_zero s'
  exact ⟨U, I, e, hreplacement, hseg, hesoc, s, i, j, hij,
    ⟨a.trans h1⟩,
    f.comp b.toIntertwiningMap, hf.comp b.injective⟩

/-- The forward product of two preceding segment socles over a nonarchimedean
local field has the two-step filtration of Zelevinsky's §6.7. -/
theorem linkedSegmentSocleGluing (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    LinkedSegmentSocleGluingStatement.{uF,uV} F T :=
  linkedSegmentSocleGluing_of_reverseProductStructure T
    (linkedSegmentSocleReverseProductStructure F T)

end Langlands.AllFieldBZ.Classification
