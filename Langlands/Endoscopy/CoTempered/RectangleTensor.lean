import Langlands.Endoscopy.CoTempered.RectanglePlacement
import Langlands.Representation.Classification.JuxtaposedShuffleDistinct
import Langlands.Representation.Classification.SegmentFullJacquetProof
import Langlands.Representation.Classification.TwoSegmentShuffleAssembly
import Langlands.Representation.Classification.TwoSegmentShufflePieces
import Langlands.Representation.Classification.UniformJacquetTensorPiece

/-! # Cuspidal tensors attached to the descents in a rectangle -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open GeneralLinear Geometric CuspidalSupport CategoryTheory PadicField.TopologicalData
  Classification Classification.ShuffleRefinement

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

/-- External tensor of integral twists in the given order. -/
def tensor {r m : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r))
    (x : Fin m → ℕ) : Rep.{v} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier) :=
  letI := T.topology
  Rep.of (FiniteTensor.external (fun i => (T.segmentFactor A.obj (x i : ℝ)).representation))

theorem tensor_irreducible {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r))
    (x : Fin m → ℕ) : Representation.IsIrreducible (tensor T hr A x).ρ := by
  let := T.topology
  exact (glCuspidalTensor.{v,u} p F T (m * r) (Nat.mul_pos hm hr)
    (BlockShape.uniform m r hr) (fun i => segmentSupercuspidalFactor F T A (x i : ℝ))).1

theorem eq_of_tensor_equiv {r m : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r))
    {x y : Fin m → ℕ} (E : (tensor T hr A x).ρ.Equiv (tensor T hr A y).ρ) :
    x = y := by
  let := T.topology
  funext k
  have hirr : ∀ s : ℝ, Representation.IsIrreducible (T.segmentFactor A.obj s).representation :=
    fun s => (segmentSupercuspidalFactor F T A s).property.1
  have : ∀ s : ℝ, Nontrivial (T.segmentFactor A.obj s) := fun s =>
    nontrivial_of_isIrreducible (T.segmentFactor A.obj s).representation (hρ := hirr s)
  have hE : Nonempty ((T.segmentFactor A.obj (x k : ℝ)).representation.Equiv
      (T.segmentFactor A.obj (y k : ℝ)).representation) := by
    refine nonempty_equiv_of_factor_actions (i₀ := k) (j₀ := k)
      (V := fun i => T.segmentFactor A.obj (x i : ℝ))
      (W := fun i => T.segmentFactor A.obj (y i : ℝ))
      (hρ := hirr _) (hσ := hirr _) ?_ ?_
      (equivComp E (MonoidHom.mulSingle _ k))
    · exact external_mulSingle_tprod (fun i => (T.segmentFactor A.obj (x i : ℝ)).representation) k
    · exact external_mulSingle_tprod (fun i => (T.segmentFactor A.obj (y i : ℝ)).representation) k
  exact JuxtaposedShuffle.eq_of_segmentFactor_equiv T hr A _ _ hE.some

theorem head_jacquet
    {ρ : CuspidalDatum.{v,u} T}
    (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (a : ℕ) (Δ : Segment.{v,u} T)
    (hbase : Δ.base = ρ.twist (a : ℝ))
    (Y : letI := T.topology;
      SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hY : T.IsSegmentHead Δ Y)
    (D : BlockShape Δ.degree) (hD : ∀ i, D.size i = ρ.rank)
    (x : Fin D.length → ℕ) (hx : ∀ i, x i = a + i.rev.val) :
    letI := T.topology
    Nonempty (((T.normalizedJacquetFunctor D).obj Y).representation.Equiv
      (FiniteTensor.external (fun i => ((hD i).symm ▸ T.segmentFactor A.obj (x i : ℝ) :
        SmoothRep.{0,u,v} ℂ (GeneralLinear (D.size i) F.Carrier)).representation))) := by
  let := T.topology
  obtain ⟨base, len, hlen⟩ := Δ
  dsimp only at hbase
  subst hbase
  obtain rfl := TwoSegmentShuffle.eq_uniform_of_size_eq ρ.rank_pos D hD
  have hq := hY.isSegmentQuotient
  obtain ⟨A', hA', -⟩ := id hq
  obtain ⟨e⟩ := (segmentFullJacquetFormula F T).2
    ⟨ρ.twist (a : ℝ), len, hlen⟩ A' Y hA' hq
  have hf : ∀ i, Nonempty ((T.segmentFactorsDown A'.obj len ρ.rank_pos i).representation.Equiv
      (T.segmentFactor A.obj (x i : ℝ)).representation) := by
    intro i
    have eq : (x i : ℝ) = ((len - 1 - i.val : ℕ) : ℝ) + (a : ℝ) := by
      rw [hx, Nat.cast_add, add_comm, Fin.val_rev, Nat.sub_sub, add_comm 1]
      rfl
    obtain ⟨f⟩ := JuxtaposedShuffle.nonempty_cast_iso T A hA (a : ℝ) rfl A' hA' rfl
      ((len - 1 - i.val : ℕ) : ℝ) (T.segmentFactor A.obj (x i : ℝ)) (eqToIso (by rw [eq]))
    exact ⟨SmoothRep.equivOfIso f.symm⟩
  exact ⟨e.trans (FiniteTensorFiltration.externalCongr fun i => (hf i).some)⟩

variable {ρ : CuspidalDatum.{v,u} T}
  (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := ρ.rank))
  (hA : ρ.IsRepresentedBy A) {m d : ℕ}
  (D : T.SegmentProductDatum.{v,u} (m * ρ.rank))
  (hbase : ∀ j, (D.segments j).base = ρ.twist (j.rev.val : ℝ))
  (hh : D.HasSegmentHeads)
  (w : Equiv.Perm (Fin (m * ρ.rank)))
  (S : BlockRefinement D.shape) (R : BlockRefinement (BlockShape.uniform m ρ.rank ρ.rank_pos))
  (hS : sourceLevi F.Carrier D.shape (BlockShape.uniform m ρ.rank ρ.rank_pos) w =
    refinedLevi F.Carrier D.shape S)
  (hR : sourceLevi F.Carrier (BlockShape.uniform m ρ.rank ρ.rank_pos) D.shape w⁻¹ =
    refinedLevi F.Carrier (BlockShape.uniform m ρ.rank ρ.rank_pos) R)

include hbase hh in
theorem piece_zero (hs : ¬ ∀ j i, ρ.rank ∣ (S j).size i) :
    letI := T.topology
    Subsingleton ((geometricPieceFunctor T D.shape (BlockShape.uniform m ρ.rank ρ.rank_pos)
      w S R hS hR).obj (FiniteTensor.externalSmoothObject D.blocks)) := by
  let := T.topology
  push Not at hs
  obtain ⟨j, i, hi⟩ := hs
  have hr : (D.segments j).rank = ρ.rank := by
    have h := congrArg CuspidalDatum.rank (hbase j)
    exact h
  apply SegmentEdge.geometricPiece_subsingleton T D.shape _ w S R hS hR
  apply SegmentEdge.refinedJacquet_external_subsingleton T D.shape S D.blocks j
  obtain ⟨B, _, _, q, hq⟩ := (hh j).isSegmentQuotient
  exact segment_induction_subquotient_jacquet_subsingleton_of_not_dvd T
    (D.segments j).length_pos (D.segments j).rank_pos (S j)
    ⟨i, fun h => hi (dvd_trans (dvd_of_eq hr.symm) h)⟩ B
    (D.blocks j) (SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩)

include hA hbase hh in
set_option maxHeartbeats 1000000 in
/-- Each nonvanishing piece has the word obtained by reading each row
downwards and shuffling by the target indices of the refinement. -/
theorem piece_tensor (hB : ∀ j, D.shape.size j = d * ρ.rank)
    (hw : IsMinimalRepresentative D.shape (BlockShape.uniform m ρ.rank ρ.rank_pos) w)
    (hs : ∀ j i, ρ.rank ∣ (S j).size i) :
    letI := T.topology
    ∃ x : Fin m → ℕ,
      Nonempty (((geometricPieceFunctor T D.shape (BlockShape.uniform m ρ.rank ρ.rank_pos)
        w S R hS hR).obj (FiniteTensor.externalSmoothObject D.blocks)).ρ.Equiv
        (tensor T ρ.rank_pos A x).ρ) ∧
      ∀ j i, x (placement ρ.rank_pos D.shape hB w S hS hs (j,i)) = j.val + i.rev.val := by
  let := T.topology
  let e := placement ρ.rank_pos D.shape hB w S hS hs
  let x : Fin m → ℕ := fun k => (e.symm k).1.val + (e.symm k).2.rev.val
  have hx (j : Fin D.length) (i : Fin d) : x (e (j,i)) = j.val + i.rev.val := by
    simp only [x, Equiv.symm_apply_apply]
  refine ⟨x, ⟨UniformJacquetTensorPiece.pieceEquiv F T ρ.rank_pos D.shape D.blocks
    w hw S R hS hR hs (fun i => T.segmentFactor A.obj (x i : ℝ)) ?_⟩, hx⟩
  intro j
  refine head_jacquet T A hA j.rev.val (D.segments j) (hbase j) (D.blocks j) (hh j) (S j)
    (fun i => source_size_eq_of_dvd ρ.rank_pos D.shape w S hS j i (hs j i))
    (fun i => x (refinementTargetIndex ρ.rank_pos D.shape w S j i)) ?_
  intro i
  have hl := source_length_of_dvd ρ.rank_pos D.shape w S hS j d (hB j) (hs j)
  have hpos : e (j.rev, Fin.cast hl i) = refinementTargetIndex ρ.rank_pos D.shape w S j i := by
    unfold e
    rw [placement_apply]
    refine (congrArg (fun k => refinementTargetIndex ρ.rank_pos D.shape w S k
      (Fin.cast (source_length_of_dvd ρ.rank_pos D.shape w S hS k d (hB k) (hs k)).symm
        (Fin.cast hl i))) (Fin.rev_rev j)).trans ?_
    simp
  rw [← hpos, hx]
  simp only [Fin.val_rev, Fin.val_cast, hl]

include hA hbase hh in
set_option maxHeartbeats 1800000 in
/-- A Jacquet tensor occurs at most once if the leading exponent of
each descending row occurs no earlier than in the concatenation. -/
theorem upper_count (hd : 0 < d) (hm : 0 < m) (hlen : D.length * d = m)
    (hB : ∀ j, D.shape.size j = d * ρ.rank) (x : Fin m → ℕ)
    (hx : ∀ j : Fin D.length, ∀ k, x k + 1 = j.val + d → d * j.val ≤ k.val) :
    letI := T.topology
    ∃ n, HasJordanHolderMultiplicity
      (CuspidalJacquetMultiplicity.upperJacquet T
        (BlockShape.uniform m ρ.rank ρ.rank_pos) D.induced.obj)
      (tensor T ρ.rank_pos A x) n ∧ n ≤ 1 := by
  classical
  let := T.topology
  let C := BlockShape.uniform m ρ.rank ρ.rank_pos
  obtain ⟨S, R, hS, hR, M, e, order, s, hs⟩ :=
    padicGeometricLemma.{u, max u v} p F T _ (Nat.mul_pos hm ρ.rank_pos) D.shape C
  let w : Fin M ≃ MinimalRepresentatives D.shape C := order.trans e
  let J := objectFiltrationAt s (FiniteTensor.externalSmoothObject D.blocks)
  have graded (i : Fin M) :
      Nonempty ((J.gradedRepresentation i).ρ.Equiv
        ((geometricPieceFunctor T D.shape C (w i).val (S (w i))
          (R (w i)) (hS (w i)).2.1 (hR (w i)).2.1).obj
            (FiniteTensor.externalSmoothObject D.blocks)).ρ) := by
    obtain ⟨iso⟩ := hs i
    exact ⟨Representation.equivOfIso (iso.app (FiniteTensor.externalSmoothObject D.blocks))⟩
  let P : Fin M → Prop := fun i => ∀ j k, ρ.rank ∣ (S (w i) j).size k
  have hz (i : Fin M) (hi : ¬ P i) : Subsingleton (J.gradedRepresentation i) := by
    have h := piece_zero T D hbase hh (w i).val (S _) (R _) (hS _).2.1 (hR _).2.1 hi
    exact @Function.Injective.subsingleton _ _ _ (graded i).some.toLinearEquiv.injective h
  obtain ⟨N, retained, t, ht⟩ :=
    ObjectRepFiltration.zeroFactorDeletionTheorem ℂ (C.Levi F.Carrier) _ M J P hz
  let I := {i : Fin M // P i}
  let pos (i : I) := placement ρ.rank_pos D.shape hB (w i.val).val
    (S (w i.val)) (hS (w i.val)).2.1 i.property
  have pieces (i : I) : ∃ y : Fin m → ℕ,
      Nonempty ((J.gradedRepresentation i.val).ρ.Equiv (tensor T ρ.rank_pos A y).ρ) ∧
      ∀ j k, y (pos i (j,k)) = j.val + k.rev.val := by
    obtain ⟨y, ⟨f⟩, hy⟩ := piece_tensor T A hA D hbase hh (w i.val).val (S _) (R _)
      (hS _).2.1 (hR _).2.1 hB (w i.val).property i.property
    exact ⟨y, ⟨(graded i.val).some.trans f⟩, hy⟩
  choose y hy he using pieces
  let family : I → Rep.{v} ℂ (C.Levi F.Carrier) := fun i => tensor T ρ.rank_pos A (y i)
  obtain ⟨-, hmult⟩ := finiteFamilyFiltrationMultiplicity ℂ (C.Levi F.Carrier) I _
    family (fun i => tensor_irreducible T ρ.rank_pos hm A (y i)) N retained t
    (fun i => ⟨(ht i).some.trans (hy (retained i)).some⟩)
  let τ := tensor T ρ.rank_pos A x
  let L := {i : I // Nonempty ((family i).ρ.Equiv τ.ρ)}
  refine ⟨Nat.card L, (hmult τ _).mpr rfl, ?_⟩
  have bound (i : L) (j : Fin D.length) :
      d * j.val ≤ (pos i.val (j, ⟨0, hd⟩)).val := by
    have eq : y i.val = x := eq_of_tensor_equiv T ρ.rank_pos A i.property.some
    apply hx j
    rw [← eq, he]
    simp only [Fin.val_rev]
    omega
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_one_iff.mpr
  intro i k
  apply Subtype.ext
  apply Subtype.ext
  apply w.injective
  apply Subtype.ext
  exact eq_of_row_bounds ρ.rank_pos D.shape hB (w i.val.val).val (S _)
    (hS _).2.1 (w i.val.val).property i.val.property hd hlen
    (w k.val.val).val (S _) (hS _).2.1 (w k.val.val).property k.val.property
    (bound i) (bound k)

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
