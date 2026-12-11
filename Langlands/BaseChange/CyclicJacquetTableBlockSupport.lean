import Langlands.BaseChange.CyclicJacquetCutPhase
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Representation.Classification.SegmentHeadProductCuspidalSupportProof
import Langlands.Representation.Classification.UnlinkedSegmentHeadProduct

/-! # The cuspidal support of each cyclic Steinberg Jacquet block -/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open Classification CategoryTheory Langlands.Parabolic Unramified PadicField.TopologicalData
open Langlands.Derivative (generalLinearRankCast)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
attribute [local irreducible] source target

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "SmoothAt" k =>
  SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier)

private theorem productInduction_rankCast_factors {n : ℕ} (D : BlockShape n)
    (size : Fin D.length → ℕ) (hpos : ∀ q, 0 < size q) (hsum : ∑ q, size q = n)
    (hsize : ∀ q, size q = D.size q) (A : ∀ q, SmoothAt (size q)) :
    ((T).normalizedProductInductionFunctor ⟨D.length, size, hpos, hsum⟩).obj A =
      ((T).normalizedProductInductionFunctor D).obj
        (fun q => (generalLinearRankCast T (hsize q)).obj (A q)) := by
  cases D with
  | mk length targetSize positive sum_eq =>
    have h : size = targetSize := funext hsize
    subst size
    rfl

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
  {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C)

/-- The source rows represented by the inducing positions in a target block. -/
def tableTargetRows (i : Fin C.length) :
    Fin (target w i).length ≃ {j : Fin r // 0 < (tablesEquiv (rowShape h) C w).1 i j} := by
  unfold target
  exact genShapeIndex _ _

theorem tableTargetRows_size (i : Fin C.length) (q : Fin (target w i).length) :
    (target w i).size q = (tablesEquiv (rowShape h) C w).1 i (tableTargetRows h w i q).val := by
  unfold tableTargetRows
  unfold target at q ⊢
  exact genShapeIndex_size ((tablesEquiv (rowShape h) C w).1 i)
    ((tablesEquiv (rowShape h) C w).2.1 i) q

/-- The cut position before a given target block along the source row. -/
def tableCutPrefix (i : Fin C.length) (j : Fin r) : ℕ :=
  ∑ l with l < i, (tablesEquiv (rowShape h) C w).1 l j

/-- The rank-one segments supplying the normalized induction in a target block. -/
def tableBlockSegmentDatum (i : Fin C.length) : (T).SegmentProductDatum.{max u v, u} (C.size i) :=
  let D := target w i
  let j (q : Fin D.length) := (tableTargetRows h w i q).val
  let b (q : Fin D.length) := tableCutPrefix h w i (j q)
  { length := D.length
    segments q := phasedSteinbergCutSegment.{u, v} F (d + 1) (b q) (D.size q) (ζ ^ (j q).val)
    degree_sum := (Finset.sum_congr rfl fun q _ =>
      phasedSteinbergCutSegment_degree F (d + 1) (b q) (D.size q) (D.positive q)
        (ζ ^ (j q).val)).trans D.sum_eq
    blocks q := phasedSteinbergCutHead.{u, v} F (d + 1) (b q) (D.size q) (ζ ^ (j q).val) }

/-- The normalized induced block of the actual geometric piece. -/
def steinbergTableBlock (i : Fin C.length) :=
  RefinedInductionTensor.blockRepresentations F T C (target w)
    (targetTableFactors F T w (steinbergSourceCells.{u, v} F h ζ w)) i

private theorem cut_eq_of_cast (n b : ℕ) {k l : ℕ} (e : k = l) (hk : 0 < k) (hl : 0 < l)
    (z : ℂˣ) (A : SmoothAt k)
    (he : cast (congrArg (fun t => SmoothAt t) e) A = phasedSteinbergCut.{u, v} F n b l hl z) :
    A = phasedSteinbergCut.{u, v} F n b k hk z := by
  subst l
  exact he

set_option maxHeartbeats 2200000 in
private theorem tableCell_eq_cut (i : Fin C.length) (q : Fin (target w i).length) :
    targetCellFactor w F T (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i q =
      phasedSteinbergCut.{u, v} F (d + 1) (tableCutPrefix h w i (tableTargetRows h w i q).val)
        ((target w i).size q) ((target w i).positive q) (ζ ^ (tableTargetRows h w i q).val.val) := by
  let e := tableTargetRows h w i
  obtain ⟨⟨j, hj⟩, rfl⟩ := e.symm.surjective q
  change targetCellFactor w F T (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w))
    i (tableTargetIndex w i j hj) = phasedSteinbergCut F _
      (tableCutPrefix h w i (e (e.symm ⟨j, hj⟩)).val) _ _ (ζ ^ (e (e.symm ⟨j, hj⟩)).val.val)
  rw [e.apply_symm_apply]
  exact cut_eq_of_cast F (d + 1) (tableCutPrefix h w i j)
    (tableTargetIndex_size w i j hj) _ hj _ _
    (cyclicJacquetSteinbergCellModel.{u, v} F h ζ w i j hj)

set_option maxHeartbeats 2500000 in
private theorem tableBlockSegmentDatum_equiv (i : Fin C.length) :
    Nonempty ((tableBlockSegmentDatum.{u, v} F h ζ w i).induced.representation.Equiv
      (steinbergTableBlock.{u, v} F h ζ w i)) := by
  let D := target w i
  let M := tableBlockSegmentDatum.{u, v} F h ζ w i
  let X := fun q => targetCellFactor w F T
    (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i q
  let j (q : Fin D.length) := (tableTargetRows h w i q).val
  let b (q : Fin D.length) := tableCutPrefix h w i (j q)
  have hsize (q : Fin D.length) : (M.segments q).degree = D.size q :=
    phasedSteinbergCutSegment_degree F (d + 1) (b q) (D.size q) (D.positive q) (ζ ^ (j q).val)
  let A (q : Fin D.length) := (generalLinearRankCast T (hsize q)).obj (M.blocks q)
  have hi : M.induced = ((T).normalizedProductInductionFunctor D).obj A :=
    productInduction_rankCast_factors F D (fun q => (M.segments q).degree)
      (fun q => (M.segments q).degree_pos) M.degree_sum hsize M.blocks
  have hA (q : Fin D.length) : A q = X q :=
    ((phasedSteinbergCut_isSegmentHead.{u, v} F (d + 1) (b q) (D.size q) (D.positive q)
      (ζ ^ (j q).val)).2).trans (tableCell_eq_cut F h ζ w i q).symm
  change Nonempty (M.induced.representation.Equiv
    ((T).normalizedProductInduced D (fun q => (X q).representation)))
  rw [hi]
  exact ⟨(T).normalizedProductInducedEquiv D (fun q => SmoothRep.equivOfIso (eqToIso (hA q)))⟩

private theorem tableBlockSegmentDatum_unlinked (i : Fin C.length)
    (hζ : IsPrimitiveRoot ζ r) (hz : ‖(ζ : ℂ)‖ = 1) :
    (tableBlockSegmentDatum.{u, v} F h ζ w i).multisegment.IsUnlinked := by
  classical
  let M := tableBlockSegmentDatum.{u, v} F h ζ w i
  let e := tableTargetRows h w i
  intro Δ hΔ Γ hΓ
  obtain ⟨q, rfl⟩ : ∃ q, M.segments q = Δ := by
    simpa [M, SegmentProductDatum.multisegment] using hΔ
  obtain ⟨q', rfl⟩ : ∃ q', M.segments q' = Γ := by
    simpa [M, SegmentProductDatum.multisegment] using hΓ
  by_cases hqq : q = q'
  · subst q'
    exact (M.segments q).not_isLinked_self
  have hphase : ζ ^ (e q).val.val ≠ ζ ^ (e q').val.val := by
    intro H
    exact hqq (e.injective (Subtype.ext (Fin.ext (hζ.pow_inj (e q).val.isLt (e q').val.isLt H))))
  exact phasedSteinbergCuts_unlinked.{u, v} F _ _ _ _ _ _ _ _
    (by
      change ‖(ζ : ℂ) ^ (e q).val.val‖ = 1
      rw [norm_pow, hz, one_pow])
    (by
      change ‖(ζ : ℂ) ^ (e q').val.val‖ = 1
      rw [norm_pow, hz, one_pow]) hphase

/-- Each target block is the normalized product of its cut segment heads.
For primitive norm-one phase the block is irreducible and has the multiset
of all cut segment members as its cuspidal support. -/
def CyclicJacquetTableBlockSupportStatement (i : Fin C.length) : Prop :=
  let M := tableBlockSegmentDatum.{u, v} F h ζ w i
  Nonempty (M.induced.representation.Equiv (steinbergTableBlock.{u, v} F h ζ w i)) ∧
  M.HasSegmentHeads ∧
  (IsPrimitiveRoot ζ r → ‖(ζ : ℂ)‖ = 1 →
    M.induced.IsIrreducible ∧ (T).IsSupercuspidalSupport M.induced M.multisegment.cuspidalContent)

set_option maxHeartbeats 2500000 in
theorem cyclicJacquetTableBlockSupport (i : Fin C.length) :
    CyclicJacquetTableBlockSupportStatement.{u, v} F h ζ w i := by
  let M := tableBlockSegmentDatum.{u, v} F h ζ w i
  let D := target w i
  let j (q : Fin D.length) := (tableTargetRows h w i q).val
  have hM : M.HasSegmentHeads := fun q =>
    (phasedSteinbergCut_isSegmentHead.{u, v} F (d + 1) (tableCutPrefix h w i (j q)) (D.size q)
      (D.positive q) (ζ ^ (j q).val)).1
  refine ⟨tableBlockSegmentDatum_equiv F h ζ w i, hM, ?_⟩
  intro hprim hζ
  let ψ := (HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier).some
  have hirr {N : ℕ} (hN : 0 < N) (E : (T).SegmentProductDatum.{max u v, u} N)
      (hE : E.HasSegmentHeads) (hu : E.multisegment.IsUnlinked) : E.induced.IsIrreducible := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact unlinkedSegmentHeadProduct_isIrreducible T ψ E hE hu
  have hi := hirr (C.positive i) M hM (tableBlockSegmentDatum_unlinked F h ζ w i hprim hζ)
  exact ⟨hi, segmentHeadProductCuspidalSupport.{u, v} F T _ M hM hi⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
