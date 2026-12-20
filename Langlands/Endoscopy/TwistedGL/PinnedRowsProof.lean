import Langlands.Endoscopy.TwistedGL.PinnedRowsStatement
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Unitary.Restriction
import Langlands.Representation.Induction.HeterogeneousPairs

/-! # Transport of row maps by the pinned twist -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining

universe u v z

section Labels

variable {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

local notation "Sθ" => thetaRefinement B S

private theorem thetaFlatLength : (B.reverse.flatten Sθ).length = (B.flatten S).length :=
  Equiv.sum_comp Fin.revPerm (fun i => (S i).length)

/-- Reversing both coordinates reverses the consecutive numbering. -/
theorem thetaFlatIndex (k : Fin (B.reverse.flatten Sθ).length) (j : Fin (B.flatten S).length)
    (h : k.val = j.val) :
    (B.flattenBlockEquiv S).symm j.rev =
      let a := (B.reverse.flattenBlockEquiv Sθ).symm k
      ⟨a.1.rev, a.2.rev⟩ := by
  let E := B.reverse.flattenBlockEquiv Sθ
  let D := B.flattenBlockEquiv S
  let r (q : Σ i, Fin (Sθ i).length) := D ⟨q.1.rev, q.2.rev⟩
  let f (a : Fin (B.reverse.flatten Sθ).length) := r (E.symm a)
  have hf : StrictAnti f := by
    intro a b hab
    obtain ⟨⟨i, x⟩, rfl⟩ := E.surjective a
    obtain ⟨⟨i', x'⟩, rfl⟩ := E.surjective b
    simp only [f, Equiv.symm_apply_apply]
    unfold r
    apply (B.flattenBlockEquiv_lt_iff S _ _).mpr
    have ht := (B.reverse.flattenBlockEquiv_lt_iff Sθ _ _).mp hab
    dsimp only at ht ⊢
    rcases ht with hi | ⟨rfl, hx⟩
    · exact Or.inl (Fin.rev_lt_rev.mpr hi)
    · exact Or.inr ⟨rfl, Fin.rev_lt_rev.mpr (show x < x' from hx)⟩
  have hm : StrictMono (fun a => Fin.cast (thetaFlatLength B S).symm (f a).rev) :=
    fun _ _ ha => Fin.rev_lt_rev.mpr (hf ha)
  have hj : (f k).rev = j := Fin.ext ((congrArg Fin.val
    (show Fin.cast (thetaFlatLength B S).symm (f k).rev = k from
      le_antisymm hm.apply_le hm.le_apply)).trans h)
  apply (B.flattenBlockEquiv S).injective
  rw [Equiv.apply_symm_apply, ← hj, Fin.rev_rev]

theorem thetaFlatShape : B.reverse.flatten Sθ = (B.flatten S).reverse := by
  refine BlockShape.ext_of_size (thetaFlatLength B S) fun k => ?_
  let j := Fin.cast (thetaFlatLength B S) k
  let size (a : Σ i, Fin (S i).length) := (S a.1).size a.2
  exact congrArg size (thetaFlatIndex B S k j rfl).symm

theorem thetaFlatParameter (v : ∀ i, Fin (S i).length → ℝ) :
    HEq (firstParameter B.reverse Sθ (thetaOffsets B S v))
      (thetaParameter (firstParameter B S v)) := by
  refine params_heq_of_cast (thetaFlatShape B S) _ _ fun k => ?_
  let j := Fin.cast (thetaFlatLength B S) k
  let w (a : Σ i, Fin (S i).length) : ℂ := v a.1 a.2
  let a := (B.reverse.flattenBlockEquiv Sθ).symm k
  change (0 : ℂ) + ↑(-v a.1.rev a.2.rev) = -(0 + w ((B.flattenBlockEquiv S).symm j.rev))
  rw [thetaFlatIndex B S k j rfl, Complex.ofReal_neg, zero_add, zero_add]

end Labels

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u,max u v} F.canonicalTopologicalData B)

local notation "𝕋" => F.canonicalTopologicalData
local notation "Sθ" => thetaRefinement B S
local notation "δθ" => thetaRowBlocks F c hc hcont B S δ
local notation "vθ" => thetaOffsets B S v
local notation "Jθ" => thetaBlocks F c hc hcont B J
local notation "Y" => refinedBlocks 𝕋 B S δ v
local notation "Yθ" => refinedBlocks 𝕋 B.reverse Sθ δθ vθ

theorem thetaFlatBlocks : HEq (firstBlocks F B.reverse Sθ δθ)
    (thetaBlocks F c hc hcont (B.flatten S) (firstBlocks F B S δ)) := by
  let := (𝕋).topology
  let := isTopologicalRing (𝕋)
  refine blocks_heq_of_cast 𝕋 (thetaFlatShape B S) _ _ fun k => ?_
  have aux : ∀ a b : Σ i, Fin (S i).length, a = b →
      HEq (SmoothRep.pullback (glTwistContinuous c ((S a.1).size a.2) hc hcont) (δ a.1 a.2))
        (SmoothRep.pullback (glTwistContinuous c ((S b.1).size b.2) hc hcont) (δ b.1 b.2)) := by
    rintro a _ rfl
    rfl
  exact aux _ _ (thetaFlatIndex B S k (Fin.cast (thetaFlatLength B S) k) rfl).symm

private theorem thetaTempered (h : TemperedRows F B S δ) : TemperedRows F B.reverse Sθ δθ := by
  let := (𝕋).topology
  let := isTopologicalRing (𝕋)
  intro i j
  obtain ⟨hi, ha, ht⟩ := h i.rev j.rev
  let θ := glTwistContinuous c ((S i.rev).size j.rev) hc hcont
  exact ⟨(isIrreducible_comp_continuousMulEquiv_iff _ θ).mpr hi,
    isAdmissible_comp_continuousMulEquiv _ θ ha,
    (𝕋).isTempered_comp_continuousMulEquiv _ θ ht⟩

private def onRow (i : Fin B.reverse.length) :=
  Classical.choice (pinnedPullback.{u,max u v,z} F c hc hcont (S i.rev) (δ i.rev)
    (fun j => (v i.rev j : ℂ))).1

private theorem rowParam (i : Fin B.reverse.length) :
    thetaParameter (fun j => (v i.rev j : ℂ)) = (fun j => (vθ i j : ℂ)) := by
  funext j
  exact (Complex.ofReal_neg _).symm

/-- Identify the pinned pullback of a real twisted product with the product
of the reversed pulled-back blocks at the negated exponents. -/
def pinnedRowEquiv (i : Fin B.reverse.length) :
    letI := F.canonicalTopologicalData.topology
    Representation.Equiv ((Y i.rev).representation.comp (glTwist c (B.size i.rev) hc).toMonoidHom)
      (Yθ i).representation := by
  let := (𝕋).topology
  let A := (yEquiv 𝕋 (S i.rev) (δ i.rev) (v i.rev)).precomp
    (glTwist c (B.size i.rev) hc).toMonoidHom
  let P := onRow F c hc hcont B S δ v i
  let C := inducedCast 𝕋 (B := Sθ i) rfl (HEq.refl (δθ i)) (heq_of_eq (rowParam B S v i))
  exact ((A.trans P.equiv).trans C).trans (yEquiv 𝕋 (Sθ i) (δθ i) (vθ i)).symm

local notation "U" => pinnedRowEquiv F c hc hcont B S δ v

theorem pinnedRowEquiv_eval (i : Fin B.reverse.length) (x : Y i.rev)
    (g : GeneralLinear (B.size i.rev) F.Carrier) :
    inducedEval (yEquiv 𝕋 (Sθ i) (δθ i) (vθ i) (U i x)) g =
      thetaTensor F c hc hcont (S i.rev) (δ i.rev)
        (inducedEval (yEquiv 𝕋 (S i.rev) (δ i.rev) (v i.rev) x)
          (glTwist c (B.size i.rev) hc g)) := by
  let := (𝕋).topology
  let P := onRow F c hc hcont B S δ v i
  let D := yEquiv 𝕋 (Sθ i) (δθ i) (vθ i)
  let a := yEquiv 𝕋 (S i.rev) (δ i.rev) (v i.rev) x
  change inducedEval (D (D.symm (inducedCast 𝕋 (B := Sθ i) rfl (HEq.refl (δθ i))
    (heq_of_eq (rowParam B S v i)) (P.equiv.toLinearEquiv a)))) g = _
  rw [Representation.Equiv.apply_symm_apply, inducedCast_eval]
  exact P.eval a g

variable (q : RowMaps F B S δ v J)

private def pinnedMap : RowMaps F B.reverse Sθ δθ vθ Jθ := by
  let := (𝕋).topology
  intro i
  let L : Representation.IntertwiningMap
      ((Y i.rev).representation.comp (glTwist c (B.size i.rev) hc).toMonoidHom)
      (Jθ i).representation :=
    ⟨(q i.rev).toLinearMap, fun g => (q i.rev).isIntertwining' (glTwist c (B.size i.rev) hc g)⟩
  exact L.comp (U i).symm.toIntertwiningMap

theorem isPinnedRows_iff (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ) : IsPinnedRows F c hc hcont B S δ v J q qθ ↔
    ∀ (i : Fin B.reverse.length) (x : Y i.rev), qθ i (U i x) = q i.rev x := by
  let := (𝕋).topology
  constructor
  · intro h i x
    obtain ⟨y, hy, he⟩ := h i x
    have hxy : U i x = y := by
      apply (yEquiv 𝕋 (Sθ i) (δθ i) (vθ i)).toLinearEquiv.injective
      exact induced_ext 𝕋 fun g =>
        (pinnedRowEquiv_eval F c hc hcont B S δ v i x g).trans (he g).symm
    rw [hxy]
    exact hy
  · exact fun h i x => ⟨U i x, h i x, pinnedRowEquiv_eval F c hc hcont B S δ v i x⟩

private theorem pinnedMap_unique : ∃! a, IsPinnedRows F c hc hcont B S δ v J q a := by
  let := (𝕋).topology
  refine ⟨pinnedMap F c hc hcont B S δ v J q, ?_, ?_⟩
  · refine (isPinnedRows_iff F c hc hcont B S δ v J q _).mpr ?_
    intro i x
    exact congrArg (q i.rev) ((U i).symm_apply_apply x)
  · intro a ha
    have h := (isPinnedRows_iff F c hc hcont B S δ v J q a).mp ha
    funext i
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    exact (congrArg (a i) ((U i).apply_symm_apply y).symm).trans (h i ((U i).symm y))

private theorem pinnedMap_surjective (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ)
    (h : IsPinnedRows F c hc hcont B S δ v J q qθ)
    (hs : ∀ i, Function.Surjective (q i)) : ∀ i, Function.Surjective (qθ i) := by
  let := (𝕋).topology
  intro i y
  obtain ⟨x, hx⟩ := hs i.rev y
  exact ⟨U i x, ((isPinnedRows_iff F c hc hcont B S δ v J q qθ).mp h i x).trans hx⟩

private theorem thetaUnitary (h : UnitaryRowQuotients F B S δ v J) :
    UnitaryRowQuotients F B.reverse Sθ δθ vθ Jθ := by
  let := (𝕋).topology
  let := isTopologicalRing (𝕋)
  choose a ha using fun i => (h i).1.2
  obtain ⟨b, hb, _⟩ := pinnedMap_unique F c hc hcont B S δ v J a
  intro i
  let θ := glTwistContinuous c (B.size i.rev) hc hcont
  exact ⟨⟨(isIrreducible_comp_continuousMulEquiv_iff _ θ).mpr (h i.rev).1.1,
    b i, pinnedMap_surjective F c hc hcont B S δ v J a b hb ha i⟩,
    (h i.rev).2.comp θ.toMonoidHom⟩

local notation "D" => B.flatten S
local notation "Δ" => firstBlocks F B S δ
local notation "hD" => thetaFlatShape B S
local notation "hΔ" => thetaFlatBlocks F c hc hcont B S δ

/-- Flattening a family of reversed tensors gives the reversal of its flattening. -/
private theorem reverseTensor (y : ∀ i, BlockTensor 𝕋 (S i) (δ i)) :
    blockTensorCast 𝕋 hD hΔ
      (Parabolic.flattenCoefficientTensor B.reverse Sθ (fun i j => (δθ i j : Type (max u v)))
        (PiTensorProduct.tprod ℂ (fun i => thetaTensor F c hc hcont (S i.rev) (δ i.rev) (y i.rev)))) =
    thetaTensor F c hc hcont D Δ
      (Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type (max u v)))
        (PiTensorProduct.tprod ℂ y)) := by
  let V := fun i j => (δ i j : Type (max u v))
  let V' := fun i j => (δθ i j : Type (max u v))
  let A := Parabolic.flattenCoefficientTensor B S V
  let C := Parabolic.flattenCoefficientTensor B.reverse Sθ V'
  let L := blockTensorCast 𝕋 hD hΔ
  let Q := PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) Fin.revPerm
  let I := PiTensorProduct.map (fun i : Fin B.reverse.length =>
    (thetaTensor F c hc hcont (S i.rev) (δ i.rev)).toLinearMap)
  let M := thetaTensor F c hc hcont D Δ
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length)
    (fun a => V a.1 a.2)
  have hi (w : ∀ i, BlockTensor 𝕋 (S i) (δ i)) : I (Q (PiTensorProduct.tprod ℂ w)) =
      PiTensorProduct.tprod ℂ (fun i : Fin B.reverse.length =>
        thetaTensor F c hc hcont (S i.rev) (δ i.rev) (w i.rev)) := by
    refine (congrArg I (PiTensorProduct.reindex_tprod Fin.revPerm w)).trans ?_
    exact PiTensorProduct.map_tprod _ _
  have h : (L.toLinearMap.comp (C.toLinearMap.comp (I.comp Q.toLinearMap))).comp R.toLinearMap =
      (M.toLinearMap.comp A.toLinearMap).comp R.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change L (C (I (Q (R (PiTensorProduct.tprod ℂ x))))) = M (A (R (PiTensorProduct.tprod ℂ x)))
    rw [show R (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ
      (fun i => PiTensorProduct.tprod ℂ (fun j => x ⟨i, j⟩)) from
        FiniteTensor.sigmaRegroupLinearEquiv_tprod ℂ (fun i => Fin (S i).length) _ x, hi]
    have hi' : (fun i : Fin B.reverse.length => thetaTensor F c hc hcont (S i.rev) (δ i.rev)
        (PiTensorProduct.tprod ℂ (fun j => x ⟨i.rev, j⟩))) =
        (fun i => PiTensorProduct.tprod ℂ (fun j : Fin (Sθ i).length => x ⟨i.rev, j.rev⟩)) := by
      funext i
      exact PiTensorProduct.reindex_tprod Fin.revPerm _
    rw [hi']
    have hA := Parabolic.flattenCoefficientTensor_tprod B S V (fun i j => x ⟨i, j⟩)
    have hC := Parabolic.flattenCoefficientTensor_tprod B.reverse Sθ V'
      (fun i j => x ⟨i.rev, j.rev⟩)
    have hM := PiTensorProduct.reindex_tprod Fin.revPerm (R := ℂ)
      (s := fun k => (Δ k : Type (max u v))) (fun k => x ((B.flattenBlockEquiv S).symm k))
    refine (congrArg L hC).trans (Eq.trans ?_ (congrArg M hA).symm)
    refine (blockTensorCast_tprod 𝕋 hD hΔ _ _ ?_).trans hM.symm
    intro k j hkj
    have hx {a b : Σ i, Fin (S i).length} (hab : a = b) : HEq (x a) (x b) := by
      cases hab
      rfl
    exact hx (thetaFlatIndex B S k j hkj).symm
  obtain ⟨x, hx⟩ := R.surjective (PiTensorProduct.tprod ℂ y)
  have he := LinearMap.congr_fun h x
  change L (C (I (Q (R x)))) = M (A (R x)) at he
  rw [hx, hi] at he
  exact he

private theorem blockEval_twist (i : Fin B.reverse.length) (x : Y i.rev) :
    blockRefinementEval 𝕋 B.reverse Sθ Yθ δθ vθ (fun _ => Iso.refl _) i (U i x) =
      thetaTensor F c hc hcont (S i.rev) (δ i.rev)
        (blockRefinementEval 𝕋 B S Y δ v (fun _ => Iso.refl _) i.rev x) := by
  let := (𝕋).topology
  let := (𝕋).generalLinearTopologicalGroup (B.size i.rev)
  have h := pinnedRowEquiv_eval F c hc hcont B S δ v i x 1
  rw [map_one, yEquiv_eval, yEquiv_eval] at h
  exact h

private theorem thetaZero {m : ℕ} : thetaParameter (0 : Fin m → ℂ) = 0 :=
  funext fun _ => neg_zero

include hcont in
/-- Pull the outer section back and apply the inner intertwiners to its values.
The result can be tested by any pair of linear maps agreeing on corresponding
pure tensors. -/
private theorem outerSection (A : Blocks.{u,max u v} 𝕋 B) (C : Blocks.{u,max u v} 𝕋 B.reverse)
    (b : ∀ i : Fin B.reverse.length, letI := F.canonicalTopologicalData.topology
      Representation.Equiv ((A i.rev).representation.comp (glTwist c (B.size i.rev) hc).toMonoidHom)
        (C i).representation)
    (f : induced 𝕋 B A 0) :
    ∃ f' : induced 𝕋 B.reverse C 0, ∀ (g : GeneralLinear n F.Carrier)
      {V : Type (max u v)} [AddCommGroup V] [Module ℂ V]
      (L : BlockTensor 𝕋 B.reverse C →ₗ[ℂ] V) (M : BlockTensor 𝕋 B A →ₗ[ℂ] V),
      (∀ x : ∀ i, (A i : Type (max u v)),
        L (PiTensorProduct.tprod ℂ (fun i => b i (x i.rev))) = M (PiTensorProduct.tprod ℂ x)) →
      L (inducedEval f' g) = M (inducedEval f (glTwist c n hc g)) := by
  let := (𝕋).topology
  let Z := thetaBlocks F c hc hcont B A
  obtain ⟨P⟩ := (pinnedPullback.{u,max u v,z} F c hc hcont B A 0).1
  let a := inducedCast 𝕋 (B := B.reverse) rfl (HEq.refl Z) (heq_of_eq (thetaZero (m := B.length)))
  let d := inducedBlockMap (T := 𝕋) (B := B.reverse) (π := Z) (π' := C)
    (fun i => (b i).toIntertwiningMap) 0
  refine ⟨d (a (P.equiv.toLinearEquiv f)), ?_⟩
  intro g V _ _ L M h
  have ha : inducedEval (a (P.equiv.toLinearEquiv f)) g =
      thetaTensor F c hc hcont B A (inducedEval f (glTwist c n hc g)) := by
    unfold a
    rw [inducedCast_eval]
    exact P.eval f g
  let I := PiTensorProduct.map (fun i => (b i).toLinearMap)
  let R := thetaTensor F c hc hcont B A
  have hm : L.comp (I.comp R.toLinearMap) = M := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    have hr : R (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ
        (fun i : Fin B.reverse.length => x i.rev) :=
      PiTensorProduct.reindex_tprod (R := ℂ) Fin.revPerm x
    have hi : I (PiTensorProduct.tprod ℂ (fun i : Fin B.reverse.length => x i.rev)) =
        PiTensorProduct.tprod ℂ (fun i => b i (x i.rev)) :=
      PiTensorProduct.map_tprod (fun i => (b i).toLinearMap) (fun i => x i.rev)
    change L (I (R (PiTensorProduct.tprod ℂ x))) = M (PiTensorProduct.tprod ℂ x)
    exact (congrArg L ((congrArg I hr).trans hi)).trans (h x)
  exact (congrArg (L.comp I) ha).trans (LinearMap.congr_fun hm _)

private theorem refinement_tprod (x : ∀ i, (Y i : Type (max u v))) :
    refinementCoefficientEval 𝕋 B S Y δ v (fun _ => Iso.refl _) (PiTensorProduct.tprod ℂ x) =
      Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type (max u v)))
        (PiTensorProduct.tprod ℂ (fun i => blockRefinementEval 𝕋 B S Y δ v
          (fun _ => Iso.refl _) i (x i))) := by
  let b := blockRefinementEval 𝕋 B S Y δ v (fun _ => Iso.refl _)
  let R := Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type (max u v)))
  exact congrArg R (PiTensorProduct.map_tprod b x)

set_option maxHeartbeats 1800000 in
private theorem coefficient_twist (x : ∀ i, (Y i : Type (max u v))) :
    blockTensorCast 𝕋 hD hΔ
        (refinementCoefficientEval 𝕋 B.reverse Sθ Yθ δθ vθ (fun _ => Iso.refl _)
          (PiTensorProduct.tprod ℂ (fun i => U i (x i.rev)))) =
      thetaTensor F c hc hcont D Δ
        (refinementCoefficientEval 𝕋 B S Y δ v (fun _ => Iso.refl _) (PiTensorProduct.tprod ℂ x)) := by
  let b := blockRefinementEval 𝕋 B S Y δ v (fun _ => Iso.refl _)
  let w := fun i => b i (x i)
  have hb := funext fun i : Fin B.reverse.length =>
    blockEval_twist F c hc hcont B S δ v i (x i.rev)
  let L := blockTensorCast 𝕋 hD hΔ
  let M := thetaTensor F c hc hcont D Δ
  let C := Parabolic.flattenCoefficientTensor B.reverse Sθ (fun i j => (δθ i j : Type (max u v)))
  refine (congrArg L (refinement_tprod F B.reverse Sθ δθ vθ (fun i => U i (x i.rev)))).trans ?_
  refine Eq.trans ?_ (congrArg M (refinement_tprod F B S δ v x)).symm
  exact (congrArg L (congrArg C (congrArg (PiTensorProduct.tprod ℂ) hb))).trans
    (reverseTensor F c hc hcont B S δ w)

set_option maxHeartbeats 1800000 in
private theorem quotient_twist (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ)
    (h : IsPinnedRows F c hc hcont B S δ v J q qθ) (x : ∀ i, (Y i : Type (max u v))) :
    PiTensorProduct.map (fun i => (qθ i).toLinearMap)
        (PiTensorProduct.tprod ℂ (fun i => U i (x i.rev))) =
      thetaTensor F c hc hcont B J (PiTensorProduct.map (fun i => (q i).toLinearMap)
        (PiTensorProduct.tprod ℂ x)) := by
  have hq := funext fun i : Fin B.reverse.length =>
    (isPinnedRows_iff F c hc hcont B S δ v J q qθ).mp h i (x i.rev)
  let R := thetaTensor F c hc hcont B J
  have hr := PiTensorProduct.reindex_tprod (R := ℂ) Fin.revPerm (fun i => q i (x i))
  refine (PiTensorProduct.map_tprod (fun i => (qθ i).toLinearMap)
    (fun i => U i (x i.rev))).trans ?_
  exact (congrArg (PiTensorProduct.tprod ℂ) hq).trans (hr.symm.trans
    (congrArg R (PiTensorProduct.map_tprod (fun i => (q i).toLinearMap) x)).symm)

/-- Test equality of induced maps on corresponding input sections. -/
private theorem maps_heq {A A' C : BlockShape n} {π : Blocks.{u,max u v} 𝕋 A}
    {π' : Blocks.{u,max u v} 𝕋 A'} {τ : Blocks.{u,max u v} 𝕋 C}
    {s : Fin A.length → ℂ} {s' : Fin A'.length → ℂ} {t t' : Fin C.length → ℂ}
    (hA : A' = A) (hπ : HEq π' π) (hs : HEq s' s) (ht : t' = t)
    (R' : InducedMap 𝕋 A' π' s' τ t') (R : InducedMap 𝕋 A π s τ t)
    (he : ∀ x : induced 𝕋 A π s, ∃ y : induced 𝕋 A' π' s',
      inducedCast 𝕋 hA hπ hs y = x ∧ ∀ g, inducedEval (R' y) g = inducedEval (R x) g) :
    HEq R' R := by
  let := (𝕋).topology
  subst A'
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  subst t'
  apply heq_of_eq
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, heval⟩ := he x
  change y = x at hy
  subst y
  exact induced_ext 𝕋 heval

private theorem transport_eval {A C : BlockShape n} {π : Blocks.{u,max u v} 𝕋 A}
    {τ : Blocks.{u,max u v} 𝕋 C} {s : Fin A.length → ℂ} {t : Fin C.length → ℂ}
    (P : PinnedPullback F c hc hcont A π s) (Q : PinnedPullback F c hc hcont C τ t)
    (R : InducedMap 𝕋 A π s τ t) (x : induced 𝕋 A π s) (g : GeneralLinear n F.Carrier) :
    inducedEval (PinnedPullback.transport P Q R (P.equiv.toLinearEquiv x)) g =
      thetaTensor F c hc hcont C τ (inducedEval (R x) (glTwist c n hc g)) := by
  let := (𝕋).topology
  change inducedEval (Q.equiv.toLinearEquiv (R (P.equiv.toLinearEquiv.symm
    (P.equiv.toLinearEquiv x)))) g = _
  rw [LinearEquiv.symm_apply_apply]
  exact Q.eval _ g

local notation "E" => refinementSourceEquiv 𝕋 B S Y δ v 0 (fun _ => Iso.refl _)
local notation "Eθ" => refinementSourceEquiv 𝕋 B.reverse Sθ Yθ δθ vθ 0 (fun _ => Iso.refl _)

private theorem fromRows_eval (f : induced 𝕋 B Y 0) (g : GeneralLinear n F.Carrier) :
    inducedEval (fromRows F B S δ v J q 0 (E f)) g =
      PiTensorProduct.map (fun i => (q i).toLinearMap) (inducedEval f g) := by
  let := (𝕋).topology
  change inducedEval (inducedBlockMap (T := 𝕋) (B := B) (π := Y) (π' := J) q 0
    ((E).symm (E f))) g = _
  rw [Representation.Equiv.symm_apply_apply]
  rfl

local notation "rA" => refinementCoefficientEval 𝕋 B S Y δ v (fun _ => Iso.refl _)
local notation "rC" => refinementCoefficientEval 𝕋 B.reverse Sθ Yθ δθ vθ (fun _ => Iso.refl _)

set_option maxHeartbeats 2400000 in
private theorem sectionComparison (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ)
    (h : IsPinnedRows F c hc hcont B S δ v J q qθ) (f : induced 𝕋 B Y 0) :
    ∃ f' : induced 𝕋 B.reverse Yθ 0, ∀ g : GeneralLinear n F.Carrier,
      let x := inducedEval f (glTwist c n hc g)
      let y := inducedEval f' g
      blockTensorCast 𝕋 hD hΔ (rC y) = thetaTensor F c hc hcont D Δ (rA x) ∧
      PiTensorProduct.map (fun i => (qθ i).toLinearMap) y =
        thetaTensor F c hc hcont B J (PiTensorProduct.map (fun i => (q i).toLinearMap) x) := by
  obtain ⟨f', hf'⟩ := outerSection F c hc hcont B Y Yθ U f
  refine ⟨f', fun g => ⟨?_, ?_⟩⟩
  · exact hf' g ((blockTensorCast 𝕋 hD hΔ).toLinearMap.comp rC)
      ((thetaTensor F c hc hcont D Δ).toLinearMap.comp rA)
      (coefficient_twist F c hc hcont B S δ v)
  · exact hf' g (PiTensorProduct.map (fun i => (qθ i).toLinearMap))
      ((thetaTensor F c hc hcont B J).toLinearMap.comp
        (PiTensorProduct.map (fun i => (q i).toLinearMap)))
      (quotient_twist F c hc hcont B S δ v J q qθ h)

set_option maxHeartbeats 3000000 in
private theorem refinedInput (P : PinnedPullback F c hc hcont D Δ (firstParameter B S v))
    (f : induced 𝕋 B Y 0) (f' : induced 𝕋 B.reverse Yθ 0)
    (h : ∀ g, blockTensorCast 𝕋 hD hΔ (rC (inducedEval f' g)) =
      thetaTensor F c hc hcont D Δ (rA (inducedEval f (glTwist c n hc g)))) :
    letI := (𝕋).topology
    inducedCast 𝕋 hD hΔ (thetaFlatParameter B S v) (Eθ f') = P.equiv.toLinearEquiv (E f) := by
  let := (𝕋).topology
  apply induced_ext
  intro g
  have e' := refinementSourceEquiv_eval 𝕋 B.reverse Sθ Yθ δθ vθ 0 (fun _ => Iso.refl _) f' g
  have e := refinementSourceEquiv_eval 𝕋 B S Y δ v 0 (fun _ => Iso.refl _) f (glTwist c n hc g)
  have a := inducedCast_eval 𝕋 hD hΔ (thetaFlatParameter B S v) (Eθ f') g
  have b := P.eval (E f) g
  exact (a.trans (congrArg (blockTensorCast 𝕋 hD hΔ) e')).trans
    ((h g).trans (b.trans (congrArg (thetaTensor F c hc hcont D Δ) e)).symm)

set_option maxHeartbeats 3000000 in
private theorem projection (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ)
    (h : IsPinnedRows F c hc hcont B S δ v J q qθ) :
    PinnedRowProjection F c hc hcont B S δ v J q qθ := by
  let := (𝕋).topology
  intro P Q
  refine maps_heq F hD hΔ (thetaFlatParameter B S v) thetaZero.symm _ _ ?_
  intro x
  obtain ⟨a, rfl⟩ := P.equiv.toLinearEquiv.surjective x
  obtain ⟨f, hf⟩ := (E).toLinearEquiv.surjective a
  change E f = a at hf
  subst a
  obtain ⟨f', hf'⟩ := sectionComparison.{u,v,z} F c hc hcont B S δ v J q qθ h f
  refine ⟨Eθ f', ?_, fun g => ?_⟩
  · exact refinedInput.{u,v,z} F c hc hcont B S δ v P f f' fun g => (hf' g).1
  · have e' := fromRows_eval.{u,v} F B.reverse Sθ δθ vθ Jθ qθ f' g
    have e := fromRows_eval.{u,v} F B S δ v J q f (glTwist c n hc g)
    have b := transport_eval.{u,v,z} F c hc hcont P Q (fromRows F B S δ v J q 0) (E f) g
    exact e'.trans ((hf' g).2.trans (b.trans (congrArg (thetaTensor F c hc hcont B J) e)).symm)

end Rows

set_option maxHeartbeats 2000000 in
/-- The row quotient maps under the pinned twist in the diagram of AGIKMS §3.4. -/
theorem pinnedRows : PinnedRowsStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont n B S δ v J
  refine ⟨thetaFlatShape B S, thetaFlatBlocks F c hc hcont B S δ, thetaFlatParameter B S v,
    thetaTempered F c hc hcont B S δ, ?_, thetaUnitary F c hc hcont B S δ v J, fun q =>
    ⟨pinnedMap_unique F c hc hcont B S δ v J q, fun a h =>
      ⟨pinnedMap_surjective F c hc hcont B S δ v J q a h,
        projection F c hc hcont B S δ v J q a h⟩⟩⟩
  intro h i j k hjk
  exact neg_lt_neg (h i.rev (Fin.rev_lt_rev.mpr hjk))

end Langlands.Endoscopy.TwistedGL
