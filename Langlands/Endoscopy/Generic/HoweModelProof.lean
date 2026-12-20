import Langlands.Endoscopy.Generic.HoweModel
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Generic.OrbitScalingProof
import Langlands.Endoscopy.Tempered.HoweGermProof

/-! # From finite-dimensional restrictions of Fourier germs to a homogeneous model -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MulAction MeasureTheory Filter Set JacquetLanglands

/-- A finite set of points suffices even if several indices have the same representative. -/
private theorem cone_of_support {G : Type*} [Group G] [TopologicalSpace G]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {I O : Type*} [Fintype O] (D : CharacterGerm I Y O)
    (x : O → Y) (z : D.K → Y) (N : Set Y) (hc : IsClosed N)
    (he : N = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j))
    (hr : ∀ a, OrbitSupport G (x a) (D.regular a)) (hl : ∀ j, OrbitSupport G (z j) (D.lower j)) :
    D.FiniteCone G N := by
  classical
  let p : O ⊕ D.K → Y := Sum.elim x z
  let M : O ⊕ D.K → Distribution Y := Sum.elim D.regular D.lower
  have hM (i) : M i ∈ range D.regular ∪ range D.lower ∧ OrbitSupport G (p i) (M i) := by
    cases i with
    | inl a => exact ⟨Or.inl ⟨a, rfl⟩, hr a⟩
    | inr j => exact ⟨Or.inr ⟨j, rfl⟩, hl j⟩
  let L (y) := if h : y ∈ range p then M h.choose else 0
  refine ⟨hc, (finite_range p).toFinset, L, ?_, ?_⟩
  · rw [he]
    ext y
    simp only [mem_union, mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
    constructor
    · rintro (⟨a, ha⟩ | ⟨j, hj⟩)
      · exact ⟨_, ⟨Sum.inl a, rfl⟩, ha⟩
      · exact ⟨_, ⟨Sum.inr j, rfl⟩, hj⟩
    · rintro ⟨_, ⟨a | j, rfl⟩, hy⟩
      · exact Or.inl ⟨a, hy⟩
      · exact Or.inr ⟨j, hy⟩
  · intro y hy
    have h := (finite_range p).mem_toFinset.mp hy
    dsimp only [L]
    rw [dite_eq_left h]
    obtain ⟨hm, hs, hp⟩ := hM h.choose
    rw [h.choose_spec] at hs
    exact ⟨hm, (support_subset_iff_mem_supportedOn isClosed_closure _).mp hs.subset,
      subset_closure.trans hs.symm.subset, hp⟩

/-- Keep the original orbital data and chart, and choose the two coefficient families
using finite-dimensionality of the restricted dilates for each character. -/
theorem howeModel.{g,i,v,o,k} : HoweModelStatement.{g,i,v,o,k} := by
  intro F _ _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ _ μ _ _ _ _
    I π O _ D e h0 h1 x z b χ t U T L hU ht N hc hi he ho ha hj hq hq' hm hm' hg
  let := t2Space_of_finiteDimensional F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := secondCountableTopology_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  have hr (a) := orbitScaling _ _ _ (hq a) (hm a)
  have hl (j) := orbitScaling _ _ _ (hq' j) (hm' j)
  have hclosed : IsClosed N := isClosed_singleton.preimage hc
  have hcone := cone_of_support D x z N hclosed he
    (fun a => (hq a).descend.1) (fun j => (hq' j).descend.1)
  have hf : D.InvariantFiber (G := G) χ := ⟨hc, hi, hcone, hr, hl⟩
  obtain ⟨c, c', hcoeff⟩ :=
    howeGermOfFiniteRange ψ hs hn dY μ π D e χ t U hU ht hf hg
  let A : GermModel ψ μ π O :=
    { Y := Y, β := β, symm := hs, nondeg := hn, dY := dY, D := D.withCoefficients c c',
      x := x, e := e, zero := h0, one := h1, germ := hcoeff, reg := hr, lower := hl }
  have hreg (a) : orbit G (x a) ⊆ N := by
    rw [he]
    exact (subset_iUnion (fun a => orbit G (x a)) a).trans subset_union_left
  have hlow (j) : orbit G (z j) ⊆ N := by
    rw [he]
    exact (subset_iUnion (fun j => orbit G (z j)) j).trans subset_union_right
  obtain ⟨horb, hinv, -⟩ := quotientOrbits A z N hclosed hreg hlow ho ha hj hq hq'
  exact ⟨c, c', hcoeff, hr, hl, ⟨hc, hi, z, he, ho, ha, hj, hq, hq'⟩, horb, hinv, hf⟩

end Langlands.Endoscopy.Generic
