import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.HyperbolicPairProof

/-! # Recognizing an irreducible summand of a block trace -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.HyperbolicPair _root_.Matrix
open Langlands.VirtualRepresentation Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v
variable {G : Type u} [Group G] {ι : Type v} {n : ι → ℕ} {m : ℕ}

/-- The difference between the multiset trace and the proposed summand is
the trace of an actual finite-dimensional representation. -/
def TraceSummand (M : Multiset ι) (B : ∀ i, G →* ComplexGL (n i))
    (P : G →* ComplexGL m) : Prop :=
  ∃ (k : ℕ) (Q : G →* ComplexGL k), ∀ z,
    (M.map fun i => trace (B i z).val).sum = trace (P z).val + trace (Q z).val

namespace TraceSummand
section Objects
variable [TopologicalSpace G] (A R : ContinuousObjects.{u,0} G)
    (B : ι → ContinuousObjects.{u,0} G) (M : Multiset ι)

private theorem occurs (ha : A.val.IsIrreducible) (hb : ∀ i ∈ M, (B i).val.IsIrreducible)
    (h : ∀ z, (M.map fun i => (B i).val.representation.character z).sum =
      A.val.representation.character z + R.val.representation.character z) :
    ∃ i ∈ M, ∀ z, (B i).val.representation.character z = A.val.representation.character z := by
  have eq : (M.map fun i => coefficients (B i)).sum = coefficients A + coefficients R := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro z
    rw [map_sub, map_sub, map_add, map_add, map_multiset_sum, map_multiset_sum,
      Multiset.map_map, Multiset.map_map, sub_eq_zero]
    simpa only [Function.comp_apply, weilExactTrace_coefficients] using h z
  let b := basisOf A ha
  have he : ∃ i ∈ M, coefficients (B i) b ≠ 0 := by
    by_contra! hn
    have zero : (M.map fun i => coefficients (B i)).sum b = 0 := by
      clear h eq hb
      induction M using Multiset.induction_on with
      | empty => simp
      | cons i M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, hn i (Multiset.mem_cons_self _ _),
          zero_add]
        exact ih fun j hj => hn j (Multiset.mem_cons_of_mem hj)
    rw [eq,Finsupp.add_apply,coefficients_of_isIrreducible A ha,generator,
      Finsupp.single_eq_same,← weilConstituents_count] at zero
    omega
  obtain ⟨i,hi,hn⟩ := he
  have heq : coefficients (B i) = coefficients A := by
    rw [coefficients_of_isIrreducible _ (hb i hi)] at hn ⊢
    rw [coefficients_of_isIrreducible A ha]
    exact congrArg generator (by
      by_contra hne
      exact hn (Finsupp.single_eq_of_ne (Ne.symm hne)))
  refine ⟨i,hi,fun z => ?_⟩
  rw [← weilExactTrace_coefficients, heq, weilExactTrace_coefficients]

end Objects
variable {M : Multiset ι} {B : ∀ i, G →* ComplexGL (n i)} {P : G →* ComplexGL m}

private theorem realize (M : Multiset ι) (B : ∀ i, G →* ComplexGL (n i)) :
    ∃ (k : ℕ) (Q : G →* ComplexGL k), ∀ z,
      (M.map fun i => trace (B i z).val).sum = trace (Q z).val := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,1,fun z => by simp⟩
  | cons i M ih =>
    obtain ⟨k,Q,hQ⟩ := ih
    refine ⟨n i + k,sumGL.comp ((B i).prod Q),fun z => ?_⟩
    rw [Multiset.map_cons,Multiset.sum_cons,hQ]
    exact (sumTrace _ _).symm

theorem of_mem {i : ι} (hi : i ∈ M) (h : ∀ z, trace (B i z).val = trace (P z).val) :
    TraceSummand M B P := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem hi
  obtain ⟨k,Q,hQ⟩ := realize L B
  exact ⟨k,Q,fun z => by rw [Multiset.map_cons,Multiset.sum_cons,h,hQ]⟩

theorem member (hp : (matrixObject P).IsIrreducible)
    (hb : ∀ i ∈ M, (matrixObject (B i)).IsIrreducible) (h : TraceSummand M B P) :
    ∃ i ∈ M, ∀ z, trace (B i z).val = trace (P z).val := by
  obtain ⟨k,Q,hQ⟩ := h
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let obj {d : ℕ} (X : G →* ComplexGL d) : ContinuousObjects.{u,0} G :=
    ⟨matrixObject X, by
      let := moduleTopology ℂ (Module.End ℂ (matrixObject X).obj)
      exact continuous_of_discreteTopology⟩
  have tr {d : ℕ} (X : G →* ComplexGL d) (z : G) :
      (obj X).val.representation.character z = trace (X z).val := trace_toLin'_eq _
  obtain ⟨i,hi,he⟩ := occurs (obj P) (obj Q) (fun i => obj (B i)) M hp hb
    (fun z => by simp only [tr]; exact hQ z)
  exact ⟨i,hi,fun z => (tr (B i) z).symm.trans ((he z).trans (tr P z))⟩

theorem iff_member (hp : (matrixObject P).IsIrreducible)
    (hb : ∀ i ∈ M, (matrixObject (B i)).IsIrreducible) :
    TraceSummand M B P ↔ ∃ i ∈ M, ∀ z, trace (B i z).val = trace (P z).val :=
  ⟨member hp hb,fun ⟨_,hi,h⟩ => of_mem hi h⟩

end TraceSummand
end Langlands.Endoscopy.Classification
