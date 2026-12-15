import Langlands.Global.HermitianUnitaryTopology
import Langlands.Global.HermitianFrameSplitting

/-! # Compact bounds from three column evaluations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Langlands.Shimura Module Topology Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [Module.Finite R D] [Module.Free R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
local notation "V" => (D × D × D)
local notation "E" => Module.End R V
local notation "U" => frameUnitary σ a

private local instance : TopologicalSpace E := moduleTopology R E
private local instance : IsModuleTopology R E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E
private local instance : T2Space E := by
  let b := (Free.chooseBasis R E).equivFun
  let e : E ≃ₜ (Free.ChooseBasisIndex R E → R) :=
    ⟨b.toEquiv, IsModuleTopology.continuous_of_linearMap b.toLinearMap,
      IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap⟩
  exact e.symm.t2Space

omit [IsTopologicalRing D] [T2Space R] in
private theorem compact_endomorphisms (S : Set E)
    (h : ∀ x : V, ∃ C : Set V, IsCompact C ∧ ∀ g ∈ S, g x ∈ C) :
    ∃ K : Set E, IsCompact K ∧ S ⊆ K := by
  let b := Free.chooseBasis R V
  choose C hc he using h
  let F := b.constr (M' := V) R
  have hf : Continuous F := IsModuleTopology.continuous_of_linearMap F.toLinearMap
  have hk : IsCompact (univ.pi (fun j => C (b j))) := isCompact_univ_pi (fun j => hc _)
  refine ⟨_,hk.image hf,?_⟩
  intro g hg
  refine ⟨fun j => g (b j),fun j _ => he _ g hg,?_⟩
  apply b.ext
  intro j
  exact b.constr_basis R _ j

/-- Each vector has relatively compact image under this family of isometries. -/
def HasPointwiseCompactBounds (S : Set U) : Prop :=
  ∀ x : V, ∃ C : Set V, IsCompact C ∧ ∀ g ∈ S, g.val x ∈ C

/-- For unitary triples, pointwise compact bounds suffice because the inverse
is recovered by pairing with the three image columns. -/
theorem exists_compact_frameUnitary (ha : IsUnit a) {S : Set U}
    (h : HasPointwiseCompactBounds σ a S) :
    ∃ K : Set U, IsCompact K ∧ S ⊆ K := by
  obtain ⟨C,hC,hc⟩ := compact_endomorphisms (R := R) (D := D)
    ((fun g : U => g.val.toLinearMap) '' S) (by
      intro x
      obtain ⟨C,hC,hc⟩ := h x
      exact ⟨C,hC,by rintro _ ⟨g,hg,rfl⟩; exact hc g hg⟩)
  obtain ⟨J,hJ,hj⟩ := compact_endomorphisms (R := R) (D := D)
    ((fun g : U => g.val.symm.toLinearMap) '' S) (by
      intro x
      obtain ⟨C₁,h₁,hc₁⟩ := h (1,0,0)
      obtain ⟨C₂,h₂,hc₂⟩ := h (0,1,0)
      obtain ⟨C₃,h₃,hc₃⟩ := h (0,0,1)
      let F := fun z : V × V × V =>
        ((↑ha.unit⁻¹ : D) * framePair σ a z.1 x,framePair σ a z.2.2 x,framePair σ a z.2.1 x)
      have hs : Continuous σ := IsModuleTopology.continuous_of_linearMap σ.linear
      have hf : Continuous F := by unfold F framePair; fun_prop
      refine ⟨_,(h₁.prod (h₂.prod h₃)).image hf,?_⟩
      rintro _ ⟨g,hg,rfl⟩
      refine ⟨(g.val (1,0,0),g.val (0,1,0),g.val (0,0,1)),⟨hc₁ g hg,hc₂ g hg,hc₃ g hg⟩,?_⟩
      have hp (v : V) : framePair σ a (g.val v) x = framePair σ a v (g.val.symm x) := by
        simpa using g.property v (g.val.symm x)
      simp only [F,hp]
      ext <;> simp [framePair,← mul_assoc,show (↑ha.unit⁻¹ : D) * a = 1 from ha.unit.inv_val])
  have he := Units.isClosedEmbedding_embedProduct.comp (isClosedEmbedding_frameUnitaryGL σ a)
  have hop : Continuous (MulOpposite.op : E → Eᵐᵒᵖ) := MulOpposite.opHomeomorph.continuous
  refine ⟨_,he.isCompact_preimage (hC.prod (hJ.image hop)),?_⟩
  intro g hg
  exact ⟨hc ⟨g,hg,rfl⟩,_,hj ⟨g,hg,rfl⟩,rfl⟩

/-- All isometries with the images of the three splitting vectors in a
fixed compact set are contained in a compact set. -/
theorem IsFrameSplitting.compact_bound (ha : IsUnit a) {m : V} {t : D} {e : V ≃ₗ[R] V}
    (h : IsFrameSplitting σ a t m e) {C : Set V} (hc : IsCompact C) :
    ∃ K : Set U, IsCompact K ∧ ∀ g : U, g.val m ∈ C → g.val (e (0,1,0)) ∈ C →
      g.val (e (0,0,1)) ∈ C → g ∈ K := by
  let S : Set U := {g | g.val m ∈ C ∧ g.val (e (0,1,0)) ∈ C ∧ g.val (e (0,0,1)) ∈ C}
  suffices hs : ∃ K : Set U, IsCompact K ∧ S ⊆ K by
    obtain ⟨K,hK,hS⟩ := hs
    exact ⟨K,hK,fun _ h₁ h₂ h₃ => hS ⟨h₁,h₂,h₃⟩⟩
  apply exists_compact_frameUnitary σ a ha
  unfold HasPointwiseCompactBounds
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  let F := fun z : V × V × V => frameRight x.1 z.1 +
    (frameRight x.2.1 z.2.1 + frameRight x.2.2 z.2.2)
  have hf : Continuous F := by unfold F frameRight; fun_prop
  refine ⟨_,(hc.prod (hc.prod hc)).image hf,?_⟩
  intro g hg
  refine ⟨(g.val m,g.val (e (0,1,0)),g.val (e (0,0,1))),hg,?_⟩
  have hx : e x = frameRight x.1 m +
      (frameRight x.2.1 (e (0,1,0)) + frameRight x.2.2 (e (0,0,1))) := by
    rw [← h.first,← h.right,← h.right,← h.right,← map_add,← map_add]
    congr 1; ext <;> simp [frameRight]
  rw [hx,map_add,map_add,frameUnitary_right σ a ha,frameUnitary_right σ a ha,
    frameUnitary_right σ a ha]

end Langlands.Global.WeilSiegel
