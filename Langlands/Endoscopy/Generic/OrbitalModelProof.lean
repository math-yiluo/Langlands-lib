import Langlands.Endoscopy.Generic.OrbitalModel
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Generic.OrbitScalingProof

/-! # From quotient formulas to an invariant fiber and regular orbital measures -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MulAction MeasureTheory Set JacquetLanglands
universe g i v o k r

theorem orbitalModel : OrbitalModelStatement.{g,i,v,o,k,r} := by
  classical
  intro F _ _ _ _ _ Y _ _ _ _ _ G _ _ _ _ _ _ _ _ _ μ _ _ _ _ I O _ D x z b χ
    N hc hi he ho ha hj hq hq' hm hm'
  let := t2Space_of_finiteDimensional F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := secondCountableTopology_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  have hclosed : IsClosed N := isClosed_singleton.preimage hc
  have hf : D.InvariantFiber (G := G) χ := by
    let := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    refine ⟨hc,hi,⟨hclosed,?_⟩,fun a => orbitScaling _ _ _ (hq a) (hm a),
      fun j => orbitScaling _ _ _ (hq' j) (hm' j)⟩
    let S := Set.range x ∪ Set.range z
    have hS : S.Finite := (finite_range x).union (finite_range z)
    have hw (y : Y) (hy : y ∈ S) : ∃ R : Distribution Y,
        R ∈ range D.regular ∪ range D.lower ∧ OrbitSupport G y R := by
      rcases hy with ⟨a,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨_,Or.inl ⟨a,rfl⟩,(hq a).descend.1⟩
      · exact ⟨_,Or.inr ⟨j,rfl⟩,(hq' j).descend.1⟩
    choose! L hL using hw
    refine ⟨hS.toFinset,L,?_,?_⟩
    · refine he.trans ?_
      simp only [Set.Finite.mem_toFinset, S, Set.biUnion_union, Set.biUnion_range]
    · intro y hy
      obtain ⟨hmem,hs,hp⟩ := hL y (hS.mem_toFinset.mp hy)
      exact ⟨hmem,(support_subset_iff_mem_supportedOn isClosed_closure _).mp hs.subset,
        subset_closure.trans hs.symm.subset,hp⟩
  refine ⟨hf,?_⟩
  intro _ _ ψ β hs hn dY π e h0 h1 c c' hcoeff A
  have hreg (a) : orbit G (x a) ⊆ N := by
    rw [he]
    exact (subset_iUnion (fun a => orbit G (x a)) a).trans subset_union_left
  have hlow (j) : orbit G (z j) ⊆ N := by
    rw [he]
    exact (subset_iUnion (fun j => orbit G (z j)) j).trans subset_union_right
  obtain ⟨horb,hinv,_,_,havoid⟩ := quotientOrbits A z N hclosed hreg hlow ho ha hj hq hq'
  exact ⟨⟨hc,hi,z,he,ho,ha,hj,hq,hq'⟩,horb,hinv,hf,
    fun a _ _ h => ⟨(havoid a).1,(havoid a).2,h⟩⟩

end Langlands.Endoscopy.Generic
