import Langlands.Endoscopy.TwistedAubert.GroupedPullback
import Langlands.Representation.Classification.CuspidalProductDerivativeQuotientSupport
import Langlands.Representation.CuspidalSupport.BlockPermutationTensor
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-! # A whole grade as the tensor of the inductions in its rows -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric CuspidalSupport NormalizedIntertwining
open Langlands.Classification.CuspidalProductDerivativeQuotientSupport
universe u v
variable {n : ℕ} {B C : BlockShape n} {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
local notation "D" => E.canonicalTopologicalData
local instance tensorTopology : TopologicalSpace E.Carrier := (D).topology
local instance tensorTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)

namespace RowRefinement

/-- Label a target refinement by an equivalence from the flattened blocks to the
original columns. -/
def fromFlatten (S : BlockRefinement C) (f : Fin (C.flatten S).length ≃ Fin B.length)
    (h : ∀ j, (C.flatten S).size j = B.size (f j)) : RowRefinement B C where
  inner := S
  index := (C.flattenBlockEquiv S).trans f
  size a := (C.flatten_size_flattenBlockEquiv S a).symm.trans (h _)

theorem fromFlatten_row (S : BlockRefinement C) (f : Fin (C.flatten S).length ≃ Fin B.length)
    (h : ∀ j, (C.flatten S).size j = B.size (f j)) (x : RowAssignment B C)
    (hx : ∀ a, blockIndex C a = x.val (f (blockIndex (C.flatten S) a))) :
    (fromFlatten S f h).row = x.val := by
  let R := fromFlatten S f h
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := R.index.surjective i
  change R.row (R.index ⟨j,k⟩) = x.val (f (C.flattenBlockEquiv S ⟨j,k⟩))
  rw [R.row_index]
  let a : Fin ((S j).size k) := ⟨0,(S j).positive k⟩
  have ha := hx (C.index j ((S j).index k a))
  rw [blockIndex_index, C.index_index_eq_flatten S ⟨j,k⟩ a, blockIndex_index] at ha
  exact ha

end RowRefinement

namespace GLComplex.Columns
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)

private theorem cast_comp {r s t : ℕ} (e : r = s) (d : s = t)
    (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear t E.Carrier)) :
    (e.symm ▸ (d.symm ▸ A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear s E.Carrier)) :
      SmoothRep.{0,u,max u v} ℂ (GeneralLinear r E.Carrier)) = (e.trans d).symm ▸ A := by
  subst r s
  rfl

set_option maxHeartbeats 1000000 in
private theorem sorted_tensor (x : RowAssignment L.shape C) (T : BlockShape n)
    (he : T = permutedShape L.shape x.order)
    (hw : ConjugatesLevi (F := E.Carrier) L.shape T x.cell.val.val) :
    ∃ f : Fin T.length ≃ Fin L.shape.length, ∃ h : ∀ j, T.size j = L.shape.size (f j),
      (∀ a, blockIndex C a = x.val (f (blockIndex T a))) ∧
      Nonempty ((transport L.shape T x.cell.val.val hw L.source.representation).Equiv
        (T.blockTensor fun j => ((h j).symm ▸ L.blocks (f j) :
          SmoothRep.{0,u,max u v} ℂ (GeneralLinear (T.size j) E.Carrier)).representation)) := by
  subst T
  refine ⟨x.order.symm, fun _ => rfl, x.row_label, ?_⟩
  generalize hw' : x.cell.val.val = w at hw ⊢
  have he : w = L.shape.blockPermutation x.order⁻¹ := hw'.symm.trans x.cell_permutation
  clear hw'
  subst w
  exact ⟨blockPermutationTensorEquiv L.shape x.order⁻¹ hw (fun i => (L.A i).obj.representation)⟩

set_option maxHeartbeats 1800000 in
private theorem regroup_tensor (S : BlockRefinement C)
    (f : Fin (C.flatten S).length ≃ Fin L.shape.length)
    (h : ∀ j, (C.flatten S).size j = L.shape.size (f j)) :
    let R := RowRefinement.fromFlatten S f h
    let A : Parabolic.RefinedInductionTensor.Factors.{u,max u v} E D C S :=
      fun i => FiniteTensor.externalSmoothObject (L.rowBlocks R i)
    let π : Blocks.{u,max u v} D (C.flatten S) := fun j => (h j).symm ▸ L.blocks (f j)
    Nonempty (((C.flatten S).blockTensor (fun j => (π j).representation)).Equiv
      ((FiniteTensor.external (fun i => (A i).representation)).comp
        (flattenedLeviProductEquiv E.Carrier C S).toMonoidHom)) := by
  intro R A π
  let τ (i : Fin C.length) : Blocks.{u,max u v} D (S i) := fun k =>
    C.flatten_size_flattenBlockEquiv S ⟨i,k⟩ ▸ π (C.flattenBlockEquiv S ⟨i,k⟩)
  have ht : τ = L.rowBlocks R := by
    funext i k
    exact cast_comp (C.flatten_size_flattenBlockEquiv S ⟨i,k⟩).symm (h _)
      (L.blocks (f (C.flattenBlockEquiv S ⟨i,k⟩)))
  change Nonempty (((C.flatten S).blockTensor (fun j => (π j).representation)).Equiv
      ((FiniteTensor.external (fun i => (FiniteTensor.externalSmoothObject
        (L.rowBlocks R i)).representation)).comp
        (flattenedLeviProductEquiv E.Carrier C S).toMonoidHom))
  rw [← ht]
  exact ⟨FiniteTensor.flattenedTensorRegroupEquiv E D C S π⟩

set_option maxHeartbeats 2400000 in
theorem whole_piece_tensor (x : RowAssignment L.shape C) (w : MinimalRepresentatives L.shape C)
    (hx : x.cell.val = w) (S : BlockRefinement L.shape) (Q : BlockRefinement C)
    (hS : sourceLevi E.Carrier L.shape C w.val = refinedLevi E.Carrier L.shape S)
    (hQ : sourceLevi E.Carrier C L.shape w.val⁻¹ = refinedLevi E.Carrier C Q) :
    ∃ R : RowRefinement L.shape C, R.row = x.val ∧
      Nonempty (((geometricPieceFunctor D L.shape C w.val S Q hS hQ).obj L.source).ρ.Equiv
        (FiniteTensor.external fun i => (L.groupedBlocks R i).representation)) := by
  subst w
  have ht : refinedLevi E.Carrier L.shape S = ⊤ := by
    apply top_unique
    intro m _
    rw [← Geometric.leviEmbedding_mem_flattenedLevi_iff, x.source_shape S hS]
    exact ⟨m,rfl⟩
  have hw := conjugatesLevi_flatten_of_source_top L.shape C Q _ (hS.trans ht) hQ
  obtain ⟨f,h,hf,⟨e⟩⟩ := L.sorted_tensor x (C.flatten Q) (x.target_shape Q hQ) hw
  let R := RowRefinement.fromFlatten Q f h
  let A : Parabolic.RefinedInductionTensor.Factors.{u,max u v} E D C Q :=
    fun i => FiniteTensor.externalSmoothObject (L.rowBlocks R i)
  obtain ⟨u⟩ := L.regroup_tensor Q f h
  let g := inducingEquiv D C Q (A := A) (e.trans u)
  let e₁ := fullSourcePieceEquiv D L.shape C _ S Q hS hQ ht hw L.source
  let e₂ := normalizedRefinedInducedCongr D C Q g
  obtain ⟨⟨e₃,_⟩⟩ := Parabolic.refinedInductionTensor p E D n C Q A
  exact ⟨R,RowRefinement.fromFlatten_row Q f h x hf,⟨e₁.trans (e₂.trans e₃)⟩⟩

open Aubert.ActualCutComplex Parabolic in
set_option maxHeartbeats 1600000 in
theorem whole_grade_tensor (hn : 0 < n) {s : Cuts n}
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s)) (i : Fin O.length)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)) (hx : x.cell.val = O.index i) :
    ∃ R : RowRefinement L.shape (Aubert.ActualCutComplex.shape s), R.row = x.val ∧
      Nonempty (((L.support O).gradedRepresentation i).ρ.Equiv
        (FiniteTensor.external fun k => (L.groupedBlocks R k).representation)) := by
  let C := Aubert.ActualCutComplex.shape s
  choose S hS using fun w => (padicStandardIntersectionsTheorem p E n hn L.shape C w).1
  choose Q hQ using fun w => (padicStandardIntersectionsTheorem p E n hn L.shape C w).2
  obtain ⟨e⟩ := padicParabolicSupportGradedTheorem.{u,max u v} p E D n hn L.shape C _ O.index
    O.cells O.minimal S Q hS hQ i
  obtain ⟨R,hR,⟨g⟩⟩ := L.whole_piece_tensor x _ hx (S _) (Q _) (hS _).2.1 (hQ _).2.1
  let z := Representation.equivOfIso (L.supportGradedIso O i).symm
  exact ⟨R,hR,⟨z.trans ((Representation.equivOfIso (e.app L.source)).trans g)⟩⟩

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
