import Langlands.Representation.Classification.SegmentJacquetCutScalar
import Langlands.Representation.Classification.ProductLeviDualOppositeAdapter
import Langlands.Representation.Geometric.GeometricFineScalarCoordinates
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Parabolic.RefinedJacquetTensor

/-! # The first target scalar on a two-block geometric piece -/

noncomputable section

namespace Langlands.Geometric

open GeneralLinear PadicField.TopologicalData CategoryTheory Classification
open NormalizedIntertwining
open scoped BigOperators

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem inverseCoarseScalar_firstBlock_component {n : ℕ} {B : BlockShape n}
    (hB : B.length = 2) (w : MinimalRepresentatives B B.reverse)
    (R : BlockRefinement B.reverse)
    (hR : IsIntersectionRefinement (F := F.Carrier) B.reverse B w.val⁻¹ R)
    (a : F.Carrierˣ) (i : Fin B.length) :
    let S := twoBlockSourceCut w
    let hS := isIntersectionRefinement_twoBlockSourceCut F.Carrier hB w
    (refinedLeviEquiv F.Carrier B S).symm
      (inverseCoarseScalarIntersectionHom F.Carrier B B.reverse w.val S R hS.2.1 hR.2.1
        (fun k => if k.val = 0 then a else 1)) i =
      cutLeviScalar (firstTargetCut w i) (B.positive i) F.Carrier a := by
  intro S hS
  rw [inverseCoarseScalarIntersectionHom_eq_fineScalars]
  funext k
  rw [flattenedLeviEquiv_component]
  change reindex _ (GeneralLinear.scalar
    (chamberRestriction B B.reverse w.val S F.Carrier
      (fun j => if j.val = 0 then a else 1) (B.flattenBlockEquiv S ⟨i, k⟩))) = _
  rw [reindex_scalar, chamberRestriction_apply]
  let j := chamberIndex B B.reverse w.val S (B.flattenBlockEquiv S ⟨i, k⟩)
  change GeneralLinear.scalar (if j.val = 0 then a else 1) = _
  have hk : j.val = 0 ↔ firstTargetCut w i = B.size i ∨
      (0 < firstTargetCut w i ∧ firstTargetCut w i < B.size i ∧ k.val = 0) :=
    chamberIndex_eq_zero_iff_firstTargetCut hB w hS i k
  have hle := firstTargetCut_le w i
  by_cases h0 : firstTargetCut w i = 0
  · have hnot : j.val ≠ 0 := by
      intro he
      have h := hk.mp he
      have hp := B.positive i
      omega
    rw [ite_eq_right hnot, cutLeviScalar, ite_eq_left h0, map_one]
    rfl
  rw [cutLeviScalar, ite_eq_right h0]
  change GeneralLinear.scalar (if j.val = 0 then a else 1) =
    GeneralLinear.scalar (if k.val = 0 then a else 1)
  by_cases hfull : firstTargetCut w i = B.size i
  · have hlen : (S i).length = 1 := by
      change (cutBlockShape (firstTargetCut w i) (B.positive i)).length = 1
      rw [cutBlockShape_of_boundary _ (Or.inr hfull)]
      rfl
    have hk0 : k.val = 0 := by have := k.isLt; omega
    rw [ite_eq_left (hk.mpr (Or.inl hfull)), ite_eq_left hk0]
  have hc : j.val = 0 ↔ k.val = 0 := by
    rw [hk]
    omega
  simp only [hc]

set_option maxHeartbeats 1300000 in
/-- A scalar on the actual source coefficient remains scalar on the geometric
piece after conjugation and normalized refined induction. -/
private theorem geometricPiece_scalar_of_source (T : F.TopologicalData)
    {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F.Carrier B C w = refinedLevi F.Carrier B S)
    (hR : sourceLevi F.Carrier C B w⁻¹ = refinedLevi F.Carrier C R) :
    letI := T.topology
    ∀ (A : SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier))
      (a : Fin C.length → F.Carrierˣ) (c : ℂ),
      (∀ v, T.normalizedRefinedJacquet B S A.representation
        (inverseCoarseScalarIntersectionHom F.Carrier B C w S R hS hR a) v = c • v) →
      ∀ f : (geometricPieceFunctor T B C w S R hS hR).obj A,
        ((geometricPieceFunctor T B C w S R hS hR).obj A).ρ
          (C.blockScalarLevi F.Carrier a) f = c • f := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A a c h f
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  let J' := (subgroupEqualityFunctor _ _ hS.symm).obj J
  let Q := (intersectionTransportFunctor F.Carrier B C w).obj J'
  let Q' := (subgroupEqualityFunctor _ _ hR).obj Q
  let e := geometricPieceCoefficientEquiv T B C w S R hS hR A
  let m := coarseScalarRefinedLevi C R F.Carrier a
  have hQ (v : Q') : Q'.representation m v = c • v := by
    apply e.injective
    rw [map_smul]
    exact (LinearMap.congr_fun (e.isIntertwining' m) v).trans (h (e v))
  change T.normalizedRefinedInduced C R Q'.representation (C.blockScalarLevi F.Carrier a) f =
    c • f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let E := T.refinedCoarseCentralEvaluation C R Q'.representation x
  change E (T.normalizedRefinedInduced C R Q'.representation (C.blockScalarLevi F.Carrier a) f) =
    E (c • f)
  exact ((LinearMap.congr_fun (E.isIntertwining' a) f).trans (hQ (E f))).trans
    (E.toLinearMap.map_smul c f).symm

private theorem subsingleton_of_tensor_factor {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (h : Subsingleton (V i)) : Subsingleton (PiTensorProduct ℂ V) := by
  let := h
  have hz (v : PiTensorProduct ℂ V) : v = 0 := by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i
        (Subsingleton.elim (v i) 0), smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- In the reversal of a two-block induction, the first target scalar acts on
each nonzero geometric piece by the product of the twisted terminal scalars
associated to its two cuts. -/
def TwoBlockGeometricSegmentScalarStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    (n : ℕ) (B : BlockShape n) (hB : B.length = 2),
    letI := T.topology
    ∀ (π : Blocks.{uF, max uF uV} T B)
      (Δ : Fin B.length → Segment.{max uF uV, uF} T)
      (hΔ : ∀ i, (Δ i).degree = B.size i),
      (∀ i, T.IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
      ∀ (s : Fin B.length → ℂ) (w : MinimalRepresentatives B B.reverse)
        (R : BlockRefinement B.reverse)
        (hR : IsIntersectionRefinement (F := F.Carrier) B.reverse B w.val⁻¹ R),
        let S := twoBlockSourceCut w
        let hS := isIntersectionRefinement_twoBlockSourceCut F.Carrier hB w
        let G := (geometricPieceFunctor T B B.reverse w.val S R hS.2.1 hR.2.1).obj
          (leviTensor T B π s)
        Subsingleton (G : Type (max uF uV)) ∨
          ∃ j : Fin B.length → ℕ,
            (∀ i, j i ≤ (Δ i).length ∧ firstTargetCut w i = j i * (Δ i).rank) ∧
              ∀ (a : F.Carrierˣ) (v : G), G.ρ (B.reverse.firstBlockLeviScalar F.Carrier a) v =
                (∏ i, segmentCutTwistedScalar (Δ i) (j i) (s i) a) • v

set_option maxHeartbeats 1400000 in
theorem twoBlockGeometricSegmentScalar : TwoBlockGeometricSegmentScalarStatement.{uF, uV} := by
  classical
  intro p hp F T n B hB
  let := T.topology
  intro π Δ hΔ hπ s w R hR S hS G
  let A := leviTensor T B π s
  let ρ (i : Fin B.length) := (twistedBlocks T B π s i).representation
  let e := RefinedJacquetTensor.jacquetEquiv T B S
    (fun i => (twistedBlocks T B π s i).obj)
  have hcut (i : Fin B.length) : Subsingleton ((S i).JacquetModule (ρ i)) ∨
      ∃ j : ℕ, j ≤ (Δ i).length ∧ firstTargetCut w i = j * (Δ i).rank ∧
        ∀ (a : F.Carrierˣ) (v : (S i).JacquetModule (ρ i)),
          T.normalizedJacquet (S i) (ρ i)
              (cutLeviScalar (firstTargetCut w i) (B.positive i) F.Carrier a) v =
            segmentCutTwistedScalar (Δ i) j (s i) a • v :=
    segmentJacquetCutScalar.{uF, uV} p F T (Δ i) (B.size i) (hΔ i) (π i) (hπ i)
      (firstTargetCut w i) (B.positive i) (firstTargetCut_le w i) (s i)
  by_cases hz : ∃ i, Subsingleton ((S i).JacquetModule (ρ i))
  · obtain ⟨i, hi⟩ := hz
    let : Subsingleton (PiTensorProduct ℂ fun i => (S i).JacquetModule (ρ i)) :=
      subsingleton_of_tensor_factor i hi
    let : Subsingleton (RefinedJacquetModule B S A.representation) := e.injective.subsingleton
    have h := geometricPiece_scalar_of_source T B B.reverse w.val S R hS.2.1 hR.2.1 A 1 0
      (fun _ => Subsingleton.elim _ _)
    have hzero (x : G) : x = 0 := by
      simpa only [map_one, Module.End.one_apply, zero_smul] using h x
    exact Or.inl ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  obtain ⟨j, hj⟩ := Classical.axiomOfChoice fun i => (hcut i).resolve_left (fun h => hz ⟨i, h⟩)
  refine Or.inr ⟨j, fun i => ⟨(hj i).1, (hj i).2.1⟩, fun a => ?_⟩
  let a' : Fin B.reverse.length → F.Carrierˣ := fun k => if k.val = 0 then a else 1
  apply geometricPiece_scalar_of_source T B B.reverse w.val S R hS.2.1 hR.2.1 A a'
  intro v
  let m := inverseCoarseScalarIntersectionHom F.Carrier B B.reverse w.val S R hS.2.1 hR.2.1 a'
  change T.normalizedRefinedJacquet B S A.representation m v = _
  apply e.injective
  calc
    e (T.normalizedRefinedJacquet B S A.representation m v) =
        FiniteTensor.external (fun i => T.normalizedJacquet (S i) (ρ i))
          ((refinedLeviEquiv F.Carrier B S).symm m) (e v) :=
      LinearMap.congr_fun (e.isIntertwining' m) v
    _ = (∏ i, segmentCutTwistedScalar (Δ i) (j i) (s i) a) • e v := by
      refine FiniteTensor.external_eq_scalar_apply _ _ _ ?_ _
      intro i x
      rw [show (refinedLeviEquiv F.Carrier B S).symm m i =
          cutLeviScalar (firstTargetCut w i) (B.positive i) F.Carrier a from
        inverseCoarseScalar_firstBlock_component hB w R hR a i]
      exact (hj i).2.2 a x
    _ = _ := (e.toLinearEquiv.map_smul _ v).symm

end Langlands.Geometric
