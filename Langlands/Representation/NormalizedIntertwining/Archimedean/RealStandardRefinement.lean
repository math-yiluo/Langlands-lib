import Langlands.Representation.NormalizedIntertwining.Archimedean.EqualCarrierRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardListCarrier
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardBlockModel
import Langlands.Representation.Classification.SegmentProductConcatenation

/-!
# Real refinement by standard list entries

At zero inner twists, the real standard list model of each coarse block and the ordered
list of its singleton standard entries give the same ambient scalar function spaces.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open LeviTensor Langlands.FiniteConcatenation

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (B : BlockShape N) (C : BlockRefinement B)

/-- Read a family of refined entries in the order of the flattened shape. -/
def flattenBlockEntries {α : Type*} (x : ∀ i, Fin (C i).length → α) :
    Fin (B.flatten C).length → α :=
  fun k => x ((B.flattenBlockEquiv C).symm k).1 ((B.flattenBlockEquiv C).symm k).2

/-- The order on the flattened shape concatenates the lists in outer block order. -/
theorem ofFn_flattenBlockEntries {α : Type*} (x : ∀ i, Fin (C i).length → α) :
    List.ofFn (flattenBlockEntries B C x) = (List.ofFn fun i => List.ofFn (x i)).flatten :=
  ofFn_finSigmaFinEquiv (fun i => (C i).length) x

/-- Concatenation commutes with moving the coarse blocks intact. -/
theorem ofFn_permuted_flattenBlockEntries {α : Type*} (σ : Equiv.Perm (Fin B.length))
    (x : ∀ i, Fin (C i).length → α) :
    List.ofFn (fun k => flattenBlockEntries B C x ((refinedPermutation B C σ)⁻¹ k)) =
      (List.ofFn fun i => List.ofFn (x (σ⁻¹ i))).flatten := by
  let E := permutedFlattenBlockEquiv B C σ
  let E' := (permutedShape B σ).flattenBlockEquiv (permutedRefinement B C σ)
  have hl : (B.flatten C).length = ((permutedShape B σ).flatten (permutedRefinement B C σ)).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (E.symm.trans E')
  refine (List.ofFn_congr hl _).trans (?_ : _ = List.ofFn
    (flattenBlockEntries (permutedShape B σ) (permutedRefinement B C σ)
      (fun i => x (σ⁻¹ i)))) |>.trans
    (ofFn_flattenBlockEntries (permutedShape B σ) (permutedRefinement B C σ)
      (fun i => x (σ⁻¹ i)))
  apply congrArg List.ofFn
  funext k
  obtain ⟨q, rfl⟩ := E'.surjective k
  have he : Fin.cast hl.symm (E' q) = E q :=
    Fin.ext (permutedFlattenBlockEquiv_val B C σ q).symm
  rw [he]
  change flattenBlockEntries B C x
      ((refinedPermutation B C σ)⁻¹
        (refinedPermutation B C σ ((B.flattenBlockEquiv C) ⟨σ⁻¹ q.1, q.2⟩))) =
    flattenBlockEntries (permutedShape B σ) (permutedRefinement B C σ)
      (fun i => x (σ⁻¹ i)) (E' q)
  calc
    _ = flattenBlockEntries B C x ((B.flattenBlockEquiv C) ⟨σ⁻¹ q.1, q.2⟩) :=
      congrArg (flattenBlockEntries B C x) ((refinedPermutation B C σ).symm_apply_apply _)
    _ = x (σ⁻¹ q.1) q.2 :=
      congrArg (fun p : (i : Fin B.length) × Fin (C i).length => x p.1 p.2)
        ((B.flattenBlockEquiv C).symm_apply_apply ⟨σ⁻¹ q.1, q.2⟩)
    _ = _ := (congrArg (fun p : (i : Fin B.length) × Fin (C (σ⁻¹ i)).length =>
      x (σ⁻¹ p.1) p.2) (E'.symm_apply_apply q)).symm

variable (x : ∀ i, Fin (C i).length → RealBlock)
  (hx : ∀ i j, (x i j).rank = (C i).size j)

include hx

private theorem realRank_coarseLists (i : Fin B.length) :
    realRank (List.ofFn (x i)) = B.size i := by
  rw [RealCartanBlockLayout.realRank_ofFn, show (fun j => (x i j).rank) = (C i).size from funext (hx i),
    (C i).sum_eq]

private theorem realRank_flattenEntries (k : Fin (B.flatten C).length) :
    (flattenBlockEntries B C x k).rank = (B.flatten C).size k :=
  hx ((B.flattenBlockEquiv C).symm k).1 ((B.flattenBlockEquiv C).symm k).2

/-- The coarse standard list models and their refined singleton standard models have the same
induced scalar function spaces on both sides of any coarse block permutation. -/
theorem realStandard_refinementCarrierEqualities (σ : Equiv.Perm (Fin B.length)) :
    RefinementCarrierEqualities B C σ (realStandardListBlocks B (fun i => List.ofFn (x i)))
      (realStandardSingletonBlocks (B.flatten C) (flattenBlockEntries B C x)) (fun _ _ => 0) := by
  intro s
  let τ := refinedPermutation B C σ
  let e := B.flattenBlockEquiv C
  let y := flattenBlockEntries B C x
  let u := refinedParameter B C (fun _ _ => 0) s
  let dss := fun i => List.ofFn (x i)
  have hu (k : Fin (B.flatten C).length) : u k = s (e.symm k).1 := by
    simp [u, refinedParameter, e]
  change (inducedKFinite (realStandardListBlocks B dss) s =
      inducedKFinite (realStandardSingletonBlocks (B.flatten C) y) u) ∧
    (inducedKFinite (realStandardSingletonBlocks (permutedShape (B.flatten C) τ) (fun k => y (τ⁻¹ k)))
        (permutedParameter τ u) =
      inducedKFinite (realStandardListBlocks (permutedShape B σ) (fun i => dss (σ⁻¹ i)))
        (permutedParameter σ s))
  constructor
  · rw [inducedKFinite_realStandardListBlocks dss s (realRank_coarseLists B C x hx),
      inducedKFinite_realStandardSingletonBlocks y (realRank_flattenEntries B C x hx)]
    have he : realTwistedList y u = realTwistedFlatten dss s := by
      simp only [realTwistedList, hu, y, flattenBlockEntries, e]
      change List.ofFn (flattenBlockEntries B C
        (fun i j => RealComplexTwist.realBlockComplexTwist (s i) (x i j))) = _
      rw [ofFn_flattenBlockEntries, realTwistedFlatten, RealLeviSlices.flat]
      simp only [dss, List.map_ofFn]
      rfl
    exact congrArg (fun ds => kFiniteFunctions (realStandardModule N ds) (unitaryCompact ℝ N)) he.symm
  · rw [inducedKFinite_realStandardSingletonBlocks (B := permutedShape (B.flatten C) τ)
      (fun k => y (τ⁻¹ k)) (fun k => realRank_flattenEntries B C x hx (τ⁻¹ k)),
      inducedKFinite_realStandardListBlocks (B := permutedShape B σ)
        (fun i => dss (σ⁻¹ i)) _ (fun i => realRank_coarseLists B C x hx (σ⁻¹ i))]
    have he : realTwistedList (fun k => y (τ⁻¹ k)) (permutedParameter τ u) =
        realTwistedFlatten (fun i => dss (σ⁻¹ i)) (permutedParameter σ s) := by
      simp only [realTwistedList, permutedParameter, hu, y, flattenBlockEntries, e]
      change List.ofFn (fun k => flattenBlockEntries B C
        (fun i j => RealComplexTwist.realBlockComplexTwist (s i) (x i j)) (τ⁻¹ k)) = _
      rw [ofFn_permuted_flattenBlockEntries, realTwistedFlatten, RealLeviSlices.flat]
      simp only [dss, List.map_ofFn, permutedParameter]
      rfl
    exact congrArg (fun ds => kFiniteFunctions (realStandardModule N ds) (unitaryCompact ℝ N)) he

end Langlands.NormalizedIntertwining.Archimedean
