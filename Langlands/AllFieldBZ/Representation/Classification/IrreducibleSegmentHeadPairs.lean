import Langlands.AllFieldBZ.Representation.Classification.AdjacentSegmentSwapLifting
import Langlands.AllFieldBZ.Representation.Classification.SegmentOrderSupport
import Langlands.AllFieldBZ.Representation.Parabolic.ProductInductionSubrepresentation
import Langlands.Representation.Classification.SegmentSocleCriterionAssembly

noncomputable section
namespace Langlands.AllFieldBZ.Classification

open CategoryTheory Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open AdjacentSegmentSwapLifting
open Langlands.Classification.SegmentSocleCriterionAssembly
  (top_ne_bot_iff nontrivial_of_isIrreducible exists_proper_of_not_isIrreducible
    not_isIrreducible_of_proper adjacentSwap_apply_val)

universe uF uV

/-- The necessary linkage condition and exchange isomorphism for irreducible
products of two segment heads over a given local field. -/
def IrreducibleSegmentHeadPairs (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (m : ℕ) (e : T.SegmentProductDatum.{uV, uF} m) (h₂ : e.length = 2),
    (∀ i, T.IsSegmentHead (e.segments i) (e.blocks i)) →
    e.induced.representation.IsIrreducible →
    (¬ (e.segments ⟨0, by omega⟩).IsLinked (e.segments ⟨1, by omega⟩)) ∧
      Nonempty (e.induced ≅ (e.permute (e.shape.adjacentSwap 0
        (show 0 + 1 < e.length by omega))).induced)

namespace IrreducibleSegmentHeadPairs
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

section Slot
variable
  (T : F.TopologicalData) {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV}
  [∀ h, AddCommGroup (V h)] [∀ h, Module ℂ (V h)]
  (ρ : ∀ h, Representation ℂ (GeneralLinear (B.size h) F.Carrier) (V h))
  (j : Fin B.length)
private theorem normalizedProductSlotSubrepresentation_le_iff
    (hV : ∀ h : ({j}ᶜ : Set (Fin B.length)), Nontrivial (V h))
    (S U : Subrepresentation (ρ j)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    (∀ h, IsSmooth (ρ h)) →
      (Parabolic.normalizedProductSlotSubrepresentation T B ρ j S ≤
        Parabolic.normalizedProductSlotSubrepresentation T B ρ j U ↔ S ≤ U) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hρ
  exact (Parabolic.normalizedInducedSubrepresentation_le_iff T B (B.blockTensor ρ)
    (FiniteTensor.externalSlotSubrepresentation ρ j S)
    (FiniteTensor.externalSlotSubrepresentation ρ j U)
    (FiniteTensor.isSmooth_external ρ hρ)).trans
      (FiniteTensor.externalSlotSubrepresentation_le_iff ρ j hV S U)
end Slot

private def Heads {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) : Prop :=
  ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)

private theorem length_pos {m : ℕ} (e : T.SegmentProductDatum.{uV, uF} m) (hm : 0 < m) :
    0 < e.length := by
  apply Nat.pos_of_ne_zero
  intro hl
  have hs := e.degree_sum
  have : IsEmpty (Fin e.length) := by rw [hl]; infer_instance
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  omega

/-- The product of nonzero smooth blocks over a datum of positive rank is nonzero. -/
private theorem induced_nontrivial {m : ℕ} (e : T.SegmentProductDatum.{uV, uF} m) (hm : 0 < m)
    (hb : ∀ i, Nontrivial (e.blocks i)) :
    letI := T.topology
    Nontrivial e.induced := by
  let := T.topology
  let := T.generalLinearTopologicalGroup m
  let j : Fin e.length := ⟨0, length_pos e hm⟩
  have hne := Parabolic.normalizedProductSlotSubrepresentation_ne_bot T e.shape
    (fun i => (e.blocks i).representation) j (fun h => hb h.1)
    (⊤ : Subrepresentation (e.blocks j).representation)
    (top_ne_bot_iff.mpr (hb j)) (fun i => (e.blocks i).isSmooth)
  have htop := Parabolic.normalizedProductSlotSubrepresentation_top T e.shape
    (fun i => (e.blocks i).representation) j
  exact (top_ne_bot_iff (ρ := T.normalizedProductInduced e.shape
    (fun i => (e.blocks i).representation))).mp (fun hbot => hne (htop.trans hbot))

private theorem induced_nontrivial_of_heads {m : ℕ} (e : T.SegmentProductDatum.{uV,uF} m)
    (hm : 0 < m) (hs : Heads e) :
    letI := T.topology
    Nontrivial e.induced := by
  let := T.topology
  apply induced_nontrivial e hm
  intro i
  obtain ⟨_, _, hi, _⟩ := hs i
  exact nontrivial_of_isIrreducible hi

section Merged
variable {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) (j : ℕ) (h : j + 1 < d.length)

private theorem directFiber_heads (hd : Heads d) (m : Fin (d.shape.adjacentMerge j h).length) :
    Heads (directFiber d j h m) := fun _ => hd _

private theorem mergedFiber_isIrreducible (hd : Heads d)
    (hirr : letI := T.topology
      d.induced.representation.IsIrreducible) :
    letI := T.topology
    (mergedFiber d j h).induced.representation.IsIrreducible := by
  let := T.topology
  let M := d.shape.adjacentMerge j h
  let := T.generalLinearTopologicalGroup n
  by_contra hred
  have : Nontrivial (mergedFiber d j h).induced :=
    induced_nontrivial_of_heads _ (M.positive _) (directFiber_heads d j h hd _)
  obtain ⟨S, hS₀, hS₁⟩ := exists_proper_of_not_isIrreducible hred
  have hV : ∀ m : ({d.shape.adjacentMergeIndex j h}ᶜ : Set (Fin M.length)),
      Nontrivial (directFiber d j h m).induced := fun m =>
    induced_nontrivial_of_heads _ (M.positive _) (directFiber_heads d j h hd _)
  have hP₀ := Parabolic.normalizedProductSlotSubrepresentation_ne_bot T M
    (fun m => (directFiber d j h m).induced.representation) (d.shape.adjacentMergeIndex j h)
    hV S hS₀ (fun m => (directFiber d j h m).induced.isSmooth)
  have hP₁ : Parabolic.normalizedProductSlotSubrepresentation T M
      (fun m => (directFiber d j h m).induced.representation) (d.shape.adjacentMergeIndex j h) S ≠ ⊤ := by
    intro he
    apply hS₁
    apply top_unique
    apply (normalizedProductSlotSubrepresentation_le_iff T M
      (fun m => (directFiber d j h m).induced.representation) (d.shape.adjacentMergeIndex j h)
      hV ⊤ S (fun m => (directFiber d j h m).induced.isSmooth)).mp
    rw [he]
    exact le_top
  obtain ⟨e₀⟩ := regroup_direct d j h
  have hPirr : ((T.normalizedProductInductionFunctor M).obj
      (fun m => (directFiber d j h m).induced)).representation.IsIrreducible :=
    LengthTwo.isIrreducible_of_equiv (SmoothRep.equivOfIso e₀) hirr
  exact not_isIrreducible_of_proper _ hP₀ hP₁ hPirr
end Merged

variable (hp : IrreducibleSegmentHeadPairs.{uF,uV} F T)
include hp

private theorem adjacent {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) (hs : Heads d)
    (hirr : letI := T.topology; d.induced.representation.IsIrreducible)
    (i : ℕ) (hi : i + 1 < d.length) :
    letI := T.topology
    (¬ (d.segments ⟨i, by omega⟩).IsLinked (d.segments ⟨i+1, hi⟩)) ∧
      Nonempty (d.induced ≅ (d.permute (d.shape.adjacentSwap i hi)).induced) := by
  let := T.topology
  obtain ⟨hu, he⟩ := hp _ (mergedFiber d i hi) (mergedFiber_length d i hi)
    (directFiber_heads d i hi hs _) (mergedFiber_isIrreducible d i hi hs hirr)
  rw [mergedFiber_segments_zero, mergedFiber_segments_one] at hu
  exact ⟨hu, lift d i hi he⟩

private theorem separated (k : ℕ) :
    ∀ {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n), Heads d →
      (letI := T.topology; d.induced.representation.IsIrreducible) →
      ∀ (i : ℕ) (hk : i + k + 1 < d.length),
        ¬ (d.segments ⟨i, by omega⟩).IsLinked (d.segments ⟨i + k + 1, hk⟩) := by
  induction k with
  | zero =>
    intro n d hs hirr i hk
    exact (adjacent hp d hs hirr i hk).1
  | succ k ih =>
    intro n d hs hirr i hk
    let := T.topology
    have h01 : i + 1 < d.length := by omega
    obtain ⟨φ⟩ := (adjacent hp d hs hirr i h01).2
    have hs' : Heads (d.permute (d.shape.adjacentSwap i h01)) :=
      fun x => hs _
    have hirr' := LengthTwo.isIrreducible_of_equiv (SmoothRep.equivOfIso φ) hirr
    have hk' : i + 1 + k + 1 < (d.permute (d.shape.adjacentSwap i h01)).length := by
      change i + 1 + k + 1 < d.length
      omega
    have key := ih (d.permute (d.shape.adjacentSwap i h01)) hs' hirr' (i + 1) hk'
    have e1 : (d.permute (d.shape.adjacentSwap i h01)).segments ⟨i + 1, by omega⟩ =
        d.segments ⟨i, by omega⟩ := by
      refine congrArg d.segments (Fin.ext ((adjacentSwap_apply_val d.shape i h01 _).trans ?_))
      dsimp only
      split_ifs <;> omega
    have e2 : (d.permute (d.shape.adjacentSwap i h01)).segments ⟨i + 1 + k + 1, hk'⟩ =
        d.segments ⟨i + (k + 1) + 1, hk⟩ := by
      refine congrArg d.segments (Fin.ext ((adjacentSwap_apply_val d.shape i h01 _).trans ?_))
      dsimp only
      split_ifs <;> omega
    rw [e1, e2] at key
    exact key

/-- In an irreducible product of segment heads, no two segments are linked,
provided irreducible two-factor products satisfy the pair criterion. -/
theorem unlinked {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n)
    (hs : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i))
    (hirr : letI := T.topology; d.induced.representation.IsIrreducible)
    (a b : Fin d.length) : ¬ (d.segments a).IsLinked (d.segments b) := by
  have hlt (x y : Fin d.length) (hxy : x < y) : ¬ (d.segments x).IsLinked (d.segments y) := by
    have hk : x.val + (y.val - x.val - 1) + 1 < d.length := by omega
    have key := separated hp (y.val - x.val - 1) d hs hirr x.val hk
    have hy : (⟨x.val + (y.val - x.val - 1) + 1, hk⟩ : Fin d.length) = y := by
      apply Fin.ext
      simp only
      omega
    rw [hy] at key
    exact key
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hlt _ _ hab
  · exact Segment.not_isLinked_self _
  · exact fun hl => hlt _ _ hab hl.symm

end IrreducibleSegmentHeadPairs
end Langlands.AllFieldBZ.Classification
