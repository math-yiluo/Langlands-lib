import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Parabolic.OrderedProductRegroupingProof
import Langlands.Representation.Classification.SegmentProductConcatenation

/-! Ordered concatenation of actual segment product data over a local field. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.SegmentProductDatum

open Langlands.GeneralLinear CategoryTheory

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}
  {n : ℕ} (D : BlockShape n) (a : ∀ k, SegmentProductDatum.{uV,uF} T (D.size k))

/-- Concatenate in the order of the outer shape, retaining every actual block. -/
def concatenate : SegmentProductDatum.{uV,uF} T n where
  length := ∑ k, (a k).length
  segments k := (a (finSigmaFinEquiv.symm k).1).segments (finSigmaFinEquiv.symm k).2
  degree_sum := (D.flatten (fun k => (a k).shape)).sum_eq
  blocks k := (a (finSigmaFinEquiv.symm k).1).blocks (finSigmaFinEquiv.symm k).2

/-- The segment list is the ordered concatenation of the inner lists. -/
theorem concatenate_segments :
    List.ofFn (concatenate D a).segments =
      (List.ofFn (fun k => List.ofFn (a k).segments)).flatten :=
  FiniteConcatenation.ofFn_finSigmaFinEquiv (fun k => (a k).length)
    (fun k l => (a k).segments l)

/-- The actual blocks of the flattened product remain segment socles. -/
theorem concatenate_hasSegmentSocles (ha : ∀ k, (a k).HasSegmentSocles) :
    (concatenate D a).HasSegmentSocles :=
  fun l => ha (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2

set_option maxHeartbeats 900000 in
/-- Ordered induction in stages gives the product of the concatenated data. -/
theorem nonempty_concatenate_induced_iso :
    letI := T.topology
    Nonempty ((concatenate D a).induced ≅ (T.normalizedProductInductionFunctor D).obj
      (fun k => (a k).induced)) := by
  let _ := T.topology
  let S : Langlands.Geometric.BlockRefinement D := fun k => (a k).shape
  let B := (concatenate D a).shape
  let e : ((k : Fin D.length) × Fin (S k).length) ≃ Fin B.length := D.flattenBlockEquiv S
  have h (q : (k : Fin D.length) × Fin (S k).length) : (S q.1).size q.2 = B.size (e q) := by
    change ((a q.1).segments q.2).degree =
      ((a (e.symm (e q)).1).segments (e.symm (e q)).2).degree
    rw [Equiv.symm_apply_apply]
  have hc (k : Fin D.length) (j : Fin (S k).length) (x : Fin ((S k).size j)) :
      D.index k ((S k).index j x) = B.index (e ⟨k,j⟩) (Fin.cast (h ⟨k,j⟩) x) :=
    D.index_index_eq_flatten S ⟨k,j⟩ x
  have hblock (p q : (k : Fin D.length) × Fin (S k).length) (hpq : p = q)
      (hr : (S p.1).size p.2 = (S q.1).size q.2) :
      Eq.ndrec (motive := fun r =>
        SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier)) ((a p.1).blocks p.2) hr =
        (a q.1).blocks q.2 := by
    subst q
    rfl
  have hb (q : (k : Fin D.length) × Fin (S k).length) :
      Eq.ndrec (motive := fun r =>
        SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier))
        ((concatenate D a).blocks (e q)) (h q).symm = (a q.1).blocks q.2 := by
    exact hblock (e.symm (e q)) q (e.symm_apply_apply q) (h q).symm
  obtain ⟨E⟩ := Langlands.AllFieldBZ.Parabolic.orderedProductRegrouping.{uF,max uF uV}
    F T n B D S e h hc (concatenate D a).blocks
  have hf (k : Fin D.length) :
      (T.normalizedProductInductionFunctor (S k)).obj
        (fun j => (h ⟨k,j⟩).symm ▸ (concatenate D a).blocks (e ⟨k,j⟩)) = (a k).induced :=
    congrArg (T.normalizedProductInductionFunctor (S k)).obj (funext fun j => hb ⟨k,j⟩)
  exact ⟨E ≪≫ eqToIso (congrArg (T.normalizedProductInductionFunctor D).obj (funext hf))⟩

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.SegmentProductDatum
