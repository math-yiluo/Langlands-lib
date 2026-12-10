import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedSegmentRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentReindexing

/-! # Local and global reindexing of grouped segments -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private groupedFineLabel originalFineLabel groupedFineLength groupedFineLabel_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedSegmentRefinement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m start extra : ℕ} (n k : Fin m → ℕ) (h : start + (extra + 1) ≤ m)

/-- The order map on all segments obtained by reindexing within their groups. -/
def groupedSegmentOrder
    (τ : ∀ i, Equiv.Perm (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length)) :
    Equiv.Perm (Fin m) :=
  let e := intervalRefinementLabel (segmentBlockShape n k) h
  (e.symm.trans (Equiv.sigmaCongrRight τ)).trans e

theorem groupedSegmentOrder_apply
    (τ : ∀ i, Equiv.Perm (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length))
    (i : Fin (groupedSegmentShape n k h).length)
    (j : Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) :
    groupedSegmentOrder n k h τ (groupedSegmentIndex n k h i j) = groupedSegmentIndex n k h i (τ i j) := by
  let e := intervalRefinementLabel (segmentBlockShape n k) h
  change e (Equiv.sigmaCongrRight τ (e.symm (e ⟨i, j⟩))) = e ⟨i, τ i j⟩
  rw [Equiv.symm_apply_apply]
  rfl

private theorem finSigmaFinEquiv_val_congr {d : ℕ} {a b : Fin d → ℕ} (h : ∀ i, a i = b i)
    (i : Fin d) (x : Fin (a i)) (y : Fin (b i)) (hxy : x.val = y.val) :
    (finSigmaFinEquiv ⟨i, x⟩).val = (finSigmaFinEquiv ⟨i, y⟩).val := by
  obtain rfl : a = b := funext h
  obtain rfl : x = y := Fin.ext hxy
  rfl

private theorem fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) : HEq (Fin.cast h x) x := by
  subst b
  rfl

set_option maxHeartbeats 3200000 in
/-- Reindexing within groups on the fine list is the internal permutation whose
components are the fine reindexings of the local segment lists. -/
theorem groupedSegmentReindexing
    (τ : ∀ i, Equiv.Perm (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length)) :
    HEq (internalRefinementPermutation (groupedSegmentShape n k h) (groupedSegmentRefinement n k h)
      (fun i => segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (τ i)))
      (segmentReindexPermutation k (groupedSegmentOrder n k h τ)) := by
  let C := groupedSegmentShape n k h
  let R := groupedSegmentRefinement n k h
  let ρ := groupedSegmentOrder n k h τ
  let n' := n ∘ ρ
  let k' := k ∘ ρ
  let C' := groupedSegmentShape n' k' h
  let R' := groupedSegmentRefinement n' k' h
  let g := groupedSegmentIndex n k h
  have hg (i : Fin C.length) (j : Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) :
      ρ (g i j) = g i (τ i j) := groupedSegmentOrder_apply n k h τ i j
  have hk (i : Fin C.length) :
      (k ∘ g i) ∘ τ i = k' ∘ groupedSegmentIndex n' k' h i :=
    funext fun j => congrArg k (hg i j).symm
  have hl (i : Fin C.length) : (R' i).length = (R i).length := by
    change ∑ j, ((k' ∘ groupedSegmentIndex n' k' h i) j + 1) = ∑ j, ((k ∘ g i) j + 1)
    rw [← hk i]
    exact segmentReindexLength (k ∘ g i) (τ i)
  apply finPermutation_heq_of_val (groupedFineLength n k h)
  intro j
  obtain ⟨⟨i, u, v⟩, rfl⟩ := (groupedFineLabel n k h).surjective j
  obtain ⟨u, rfl⟩ := (τ i).surjective u
  have hin : Fin.cast (groupedFineLength n k h) (groupedFineLabel n k h ⟨i, τ i u, v⟩) =
      segmentPosition k ⟨g i (τ i u), v⟩ :=
    Fin.ext (groupedFineLabel_val n k h ⟨i, τ i u, v⟩)
  rw [hin]
  have hcast : k (g i (τ i u)) + 1 = k' (groupedSegmentIndex n' k' h i u) + 1 :=
    congrArg (fun z : ℕ => z + 1) (congrFun (hk i) u)
  let v' := Fin.cast hcast v
  have hv : (⟨ρ (g i u), v'⟩ : Σ j, Fin (k j + 1)) = ⟨g i (τ i u), v⟩ :=
    Sigma.ext (hg i u) (fin_cast_heq hcast v)
  let p := segmentPosition ((k ∘ g i) ∘ τ i) ⟨u, v⟩
  let p' := segmentPosition (k' ∘ groupedSegmentIndex n' k' h i) ⟨u, v'⟩
  have hpos : p.val = p'.val :=
    finSigmaFinEquiv_val_congr (fun j => congrArg (fun z : ℕ => z + 1) (congrFun (hk i) j)) u v v' rfl
  change (internalRefinementPermutation C R (fun i => segmentReindexPermutation (k ∘ g i) (τ i))
    (C.flattenBlockEquiv R ⟨i, segmentPosition (k ∘ g i) ⟨τ i u, v⟩⟩)).val =
    (segmentReindexPermutation k ρ (segmentPosition k ⟨g i (τ i u), v⟩)).val
  rw [internalRefinementPermutation_apply]
  have hrhs : segmentReindexPermutation k ρ (segmentPosition k ⟨g i (τ i u), v⟩) =
      Fin.cast (segmentReindexLength k ρ) (segmentPosition k' ⟨g i u, v'⟩) :=
    (congrArg (fun b => segmentReindexPermutation k ρ (segmentPosition k b)) hv.symm).trans
      (segmentReindexPermutation_position k ρ (g i u) v')
  calc
    _ = (C.flattenBlockEquiv R ⟨i, Fin.cast (segmentReindexLength (k ∘ g i) (τ i)) p⟩).val :=
      congrArg (fun z : Fin (R i).length => (C.flattenBlockEquiv R ⟨i, z⟩).val)
        (segmentReindexPermutation_position (k ∘ g i) (τ i) u v)
    _ = (C'.flattenBlockEquiv R' ⟨i, p'⟩).val :=
      finSigmaFinEquiv_val_congr (fun i => (hl i).symm) i _ _ hpos
    _ = (segmentPosition k' ⟨g i u, v'⟩).val := groupedFineLabel_val n' k' h ⟨i, u, v'⟩
    _ = _ := by
      simpa only [Fin.val_cast] using congrArg (Fin.val (n := ∑ i, (k i + 1))) hrhs.symm

/-- Local whole-segment reindexing inside coarse groups gives the full fine reindexing. -/
def DiscreteSeriesGroupedReindexingStatement : Prop :=
  ∀ (m start extra : ℕ) (n k : Fin m → ℕ) (h : start + (extra + 1) ≤ m)
    (τ : ∀ i, Equiv.Perm (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length)),
    HEq (internalRefinementPermutation (groupedSegmentShape n k h) (groupedSegmentRefinement n k h)
      (fun i => segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (τ i)))
      (segmentReindexPermutation k (groupedSegmentOrder n k h τ))

theorem discreteSeriesGroupedReindexing : DiscreteSeriesGroupedReindexingStatement :=
  fun _ _ _ n k h τ => groupedSegmentReindexing n k h τ

end Langlands.NormalizedIntertwining.Archimedean
