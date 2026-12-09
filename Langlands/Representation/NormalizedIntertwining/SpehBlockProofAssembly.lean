import Langlands.Representation.NormalizedIntertwining.SegmentReversalRestriction
import Langlands.Representation.NormalizedIntertwining.SpehBlockReversalImage

/-! Identify the refinement embedding using the factorization of segment reversal. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (n k : Fin m → ℕ)
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData
local notation "B" => segmentBlockShape n k
local notation "S" => segmentShape n k
local notation "r" => segmentReversal k
local notation "ρ" => segmentBlocks T k δ
local notation "revBlocks" => permutedBlocks («T» := T) («B» := S) r ρ
local notation "a" => fun (i : Fin m) (j : Fin (k i + 1)) => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)
local notation "aRev" => fun (i : Fin m) (j : Fin (k i + 1)) => a i (Fin.rev j)
local notation "revParameter" => fun s =>
  permutedParameter («B» := S) r (segmentParametersWithOffsets k a s)
local notation "e" => segmentPosition k

private theorem reversal_segment (j : Fin (S).length) :
    ((e).symm (r⁻¹ j)).1 = ((e).symm j).1 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (e).surjective j
  rw [segmentReversal_inv_segmentPosition, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private def reversalEntry (j : Fin (S).length) (v : revBlocks j) : ρ j :=
  cast (congrArg (fun i => (δ i : Type (max uF uV))) (reversal_segment n k j)) v

private def reversalEntries (v : ∀ j, revBlocks j) (i : Fin m) (c : Fin (k i + 1)) : δ i :=
  segmentOccurrenceEquiv T n k δ ((e).symm_apply_apply ⟨i, c⟩)
    (reversalEntry n k δ (e ⟨i, c⟩) (v (e ⟨i, c⟩)))

private theorem reversalEntries_heq (v : ∀ j, revBlocks j) (i : Fin m) (c : Fin (k i + 1)) :
    HEq (v (e ⟨i, c⟩)) (reversalEntries n k δ v i c) := by
  unfold reversalEntries reversalEntry
  exact ((segmentOccurrenceEquiv_heq T n k δ ((e).symm_apply_apply ⟨i, c⟩) _).trans
    (cast_heq _ _)).symm

private def reversalRegroup :
    BlockTensor T (permutedShape S r) revBlocks ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => BlockTensor T (uniformSegmentRefinement n k i) (fun _ => δ i)) :=
  (segmentReversalTensorEquiv.{uF, uV} T n k δ).trans (segmentTensorRegroup.{uF, uV} T n k δ)

set_option backward.isDefEq.respectTransparency.types false in
private theorem reversalRegroup_tprod (v : ∀ j, revBlocks j) :
    reversalRegroup.{uF, uV} n k δ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (reversalEntries n k δ v i)) := by
  have h := segmentReversalTensorEquiv_tprod.{uF, uV} T n k δ v (fun j => reversalEntry n k δ j (v j))
    (fun i j hij => by
      have h := Fin.ext hij
      subst j
      exact (cast_heq _ _).symm)
  unfold reversalRegroup
  rw [LinearEquiv.trans_apply, h]
  exact segmentTensorRegroup_tprod.{uF, uV} T n k δ (fun j => reversalEntry n k δ j (v j))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private def centeredStageInclusion
    {J : Blocks.{uF, max uF uV} T B} (i : Fin m) (b : CenteredSegmentInclusion n k δ J i) :
    letI := (T).topology
    (J i).representation.IntertwiningMap ((segmentInnerBlocks.{uF, uV} T n k δ aRev i).representation) :=
  b

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types true in
private def reversalStageEmbedding (T₀ : F.TopologicalData)
    (π : letI := T₀.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (c : ∀ i, Fin (k i + 1) → ℂ)
    {J : Blocks.{uF, max uF uV} T₀ B}
    (f : ∀ i, letI := T₀.topology; (J i).representation.IntertwiningMap
      ((segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)) i).representation)
    (s : Fin m → ℂ) :=
  (segmentReverseInductionStages.{uF, uV} T₀ n k π c s).symm.toIntertwiningMap.comp
    (@inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B J
      (segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)) f s)

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency.types true in
private def centeredReversalEmbedding
    {J : Blocks.{uF, max uF uV} T B} (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (s : Fin m → ℂ) :=
  reversalStageEmbedding.{uF, uV} n k T δ a
    (fun i => centeredStageInclusion.{uF, uV} n k δ i (b i)) s

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredReversalTensorEvaluation
    {J : Blocks.{uF, max uF uV} T B} (b : ∀ i, CenteredSegmentInclusion n k δ J i) :
    (segmentTensorRegroup.{uF, uV} T n k δ).toLinearMap.comp
      ((segmentTensorEvaluation.{uF, uV} T n k δ aRev).comp
        (PiTensorProduct.map (R := ℂ) (fun i =>
          (centeredStageInclusion.{uF, uV} n k δ i (b i)).toLinearMap))) =
      PiTensorProduct.map (R := ℂ) (fun i => centeredSegmentInclusionEval n k δ i (b i)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  let I := segmentInnerBlocks.{uF, uV} T n k δ aRev
  let V := segmentTensorRegroup.{uF, uV} T n k δ
  let E := segmentTensorEvaluation.{uF, uV} T n k δ aRev
  let L (i : Fin m) := centeredSegmentInclusionEval n k δ i (b i)
  let f (i : Fin m) := (centeredStageInclusion.{uF, uV} n k δ i (b i)).toLinearMap
  let w (i : Fin m) : I i := f i (v i)
  let x := PiTensorProduct.tprod ℂ v
  let y := PiTensorProduct.tprod ℂ (fun i => L i (v i))
  have hmap : PiTensorProduct.map (R := ℂ) f x = PiTensorProduct.tprod ℂ w :=
    PiTensorProduct.map_tprod f v
  have heval : E (PiTensorProduct.tprod ℂ w) = V.symm y :=
    segmentTensorEvaluation_tprod.{uF, uV} T n k δ aRev w
  have hout : PiTensorProduct.map (R := ℂ) L x = y :=
    PiTensorProduct.map_tprod L v
  change V (E (PiTensorProduct.map (R := ℂ) f x)) = PiTensorProduct.map (R := ℂ) L x
  exact Eq.trans (congrArg (fun z : BlockTensor T B I => V (E z)) hmap)
    (Eq.trans (congrArg (fun z : BlockTensor T S ρ => V z) heval)
      (Eq.trans (V.apply_symm_apply y) hout.symm))

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredReverseStages_regroup_eval
    (s : Fin m → ℂ) (z : induced T B (segmentInnerBlocks.{uF, uV} T n k δ aRev) s)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    reversalRegroup.{uF, uV} n k δ (inducedEval («T» := T) («B» := permutedShape S r)
        (π := revBlocks) (s := revParameter s)
        ((segmentReverseInductionStages.{uF, uV} T n k δ a s).symm.toIntertwiningMap z) g) =
      (segmentTensorRegroup.{uF, uV} T n k δ)
        (segmentTensorEvaluation.{uF, uV} T n k δ aRev
          (inducedEval (π := segmentInnerBlocks.{uF, uV} T n k δ aRev) (s := s) z g)) := by
  let e₀ : BlockTensor T S ρ :=
    segmentTensorEvaluation.{uF, uV} T n k δ aRev
      (inducedEval (π := segmentInnerBlocks.{uF, uV} T n k δ aRev) (s := s) z g)
  let U := segmentReversalTensorEquiv.{uF, uV} T n k δ
  let V := segmentTensorRegroup.{uF, uV} T n k δ
  exact Eq.trans
    (congrArg (fun q => reversalRegroup.{uF, uV} n k δ q)
      (segmentReverseInductionStages_symm_eval.{uF, uV} T n k δ a s z g))
    (congrArg (fun q : BlockTensor T S ρ => V q) (U.apply_symm_apply e₀))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredReversalEmbedding_eval
    {J : Blocks.{uF, max uF uV} T B} (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (s : Fin m → ℂ) (v : induced T B J s)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    reversalRegroup.{uF, uV} n k δ (inducedEval («T» := T) («B» := permutedShape S r)
        (π := revBlocks) (s := revParameter s) (centeredReversalEmbedding.{uF, uV} n k δ b s v) g) =
      (PiTensorProduct.map (R := ℂ) (fun i => centeredSegmentInclusionEval n k δ i (b i)))
        (inducedEval (π := J) (s := s) v g) := by
  let I := segmentInnerBlocks.{uF, uV} T n k δ aRev
  let f (i : Fin m) := centeredStageInclusion.{uF, uV} n k δ i (b i)
  let M := @inducedBlockMap.{uF, max uF uV} p _ F T _ B J I f s
  let Q := (segmentReverseInductionStages.{uF, uV} T n k δ a s).symm.toIntertwiningMap
  let V := segmentTensorRegroup.{uF, uV} T n k δ
  let E := segmentTensorEvaluation.{uF, uV} T n k δ aRev
  let z : BlockTensor T B I := inducedEval (π := I) (s := s) (M v) g
  let x : BlockTensor T B J := inducedEval (π := J) (s := s) v g
  let ev (q : induced T (permutedShape S r) revBlocks (revParameter s)) :=
    reversalRegroup.{uF, uV} n k δ
      (inducedEval («T» := T) («B» := permutedShape S r) (π := revBlocks) (s := revParameter s) q g)
  have hz : z = PiTensorProduct.map (R := ℂ) (fun i => (f i).toLinearMap) x :=
    @inducedEval_inducedBlockMap.{uF, max uF uV} p _ F T _ B J I f s v g
  have h₀ : ev ((centeredReversalEmbedding.{uF, uV} n k δ b s) v) = ev (Q (M v)) :=
    congrArg ev (Representation.IntertwiningMap.comp_apply _ _ _ Q M v)
  have h₁ : ev (Q (M v)) = V (E z) :=
    centeredReverseStages_regroup_eval.{uF, uV} n k δ s (M v) g
  have h₂ : V (E z) =
      PiTensorProduct.map (R := ℂ) (fun i => centeredSegmentInclusionEval n k δ i (b i)) x :=
    Eq.trans (congrArg (fun q : BlockTensor T B I => V (E q)) hz)
      (DFunLike.congr_fun (centeredReversalTensorEvaluation.{uF, uV} n k δ b) x)
  exact Eq.trans h₀ (Eq.trans h₁ h₂)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem inducedBlockMap_comp_center
    {N : ℕ} (T₀ : F.TopologicalData) (C : BlockShape N)
    {X Y Z : Blocks.{uF, max uF uV} T₀ C}
    (d : ∀ i, letI := T₀.topology; (X i).representation.IntertwiningMap (Y i).representation)
    (b : ∀ i, letI := T₀.topology; (Y i).representation.IntertwiningMap (Z i).representation)
    (s : Fin C.length → ℂ) :
    inducedBlockMap (π := X) (π' := Z) (fun i => (b i).comp (d i)) s =
      (inducedBlockMap (π := Y) (π' := Z) b s).comp (inducedBlockMap (π := X) (π' := Y) d s) := by
  let := T₀.topology
  let χ (i : Fin C.length) := T₀.determinantComplexPower (C.size i) (s i)
  let Xs := twistedBlocks T₀ C X s
  let Ys := twistedBlocks T₀ C Y s
  let Zs := twistedBlocks T₀ C Z s
  let d' (i : Fin C.length) : (Xs i).representation.IntertwiningMap (Ys i).representation :=
    twistIntertwining (χ i) (d i)
  let b' (i : Fin C.length) : (Ys i).representation.IntertwiningMap (Zs i).representation :=
    twistIntertwining (χ i) (b i)
  exact T₀.normalizedProductInducedMap_comp C
    (σ := fun i => (Xs i).representation) (τ := fun i => (Ys i).representation)
    (υ := fun i => (Zs i).representation) d' b'

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types true in
private structure CenteredStageFactorization
    (J : Blocks.{uF, max uF uV} T B) (A : SegmentLocalReversal.{uF, uV} T n k δ a) (i : Fin m) where
  quotient : letI := (T).topology
    (segmentInnerBlocks.{uF, uV} T n k δ a i).representation.IntertwiningMap (J i).representation
  inclusion : CenteredSegmentInclusion n k δ J i
  surjective_quotient : Function.Surjective quotient
  injective_inclusion : Function.Injective inclusion
  factor : segmentLocalReversalInStages.{uF, uV} T n k δ a A i =
    (centeredStageInclusion.{uF, uV} n k δ i inclusion).comp quotient

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem nonempty_centeredStageFactorization
    {J : Blocks.{uF, max uF uV} T B} (A : SegmentLocalReversal.{uF, uV} T n k δ a)
    (i : Fin m) (hA : letI := (T).topology
      Nonempty ((A i).range.toRepresentation.Equiv (J i).representation)) :
    Nonempty (CenteredStageFactorization.{uF, uV} n k δ J A i) := by
  let := (T).topology
  let L := segmentLocalReverseShapeEquiv.{uF, uV} T n k δ i (a i)
  obtain ⟨d, b, hd, hb, hbd⟩ := exists_imageFactorization (A i) (Classical.choice hA)
  refine ⟨⟨d, L.toIntertwiningMap.comp b, hd, L.injective.comp hb, ?_⟩⟩
  exact (congrArg (fun M => L.toIntertwiningMap.comp M) hbd).symm

section IntertwiningComposition

variable {G : Type uF} [Group G] {U V W X Y : Type (max uF uV)}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ G U} {β : Representation ℂ G V}
  {γ : Representation ℂ G W} {ξ : Representation ℂ G X} {μ : Representation ℂ G Y}

private theorem range_of_factorization (P : α.Equiv β) (Q : ξ.IntertwiningMap μ)
    (D : β.IntertwiningMap γ) (E : γ.IntertwiningMap ξ) (M : β.IntertwiningMap ξ)
    (h : M = E.comp D) (hD : Function.Surjective D) :
    (Q.comp E).range = (Q.comp (M.comp P.toIntertwiningMap)).range := by
  subst M
  change (Q.comp E).range = ((Q.comp E).comp (D.comp P.toIntertwiningMap)).range
  exact (Subrepresentation.toSubmodule_injective
    (LinearMap.range_comp_of_range_eq_top
      (f := (D.comp P.toIntertwiningMap).toLinearMap) (Q.comp E).toLinearMap
      (LinearMap.range_eq_top.mpr (hD.comp P.surjective)))).symm

end IntertwiningComposition

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem segmentReversalInducedMap_eq_comp
    (T₀ : F.TopologicalData)
    (π : letI := T₀.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (c : ∀ i, Fin (k i + 1) → ℂ)
    {J : Blocks.{uF, max uF uV} T₀ B} (s : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T₀ n k π c)
    (d : ∀ i, letI := T₀.topology
      ((segmentInnerBlocks.{uF, uV} T₀ n k π c) i).representation.IntertwiningMap (J i).representation)
    (f : ∀ i, letI := T₀.topology; (J i).representation.IntertwiningMap
      ((segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)) i).representation)
    (h : ∀ i, segmentLocalReversalInStages.{uF, uV} T₀ n k π c A i = (f i).comp (d i)) :
    segmentReversalInducedMap.{uF, uV} T₀ n k π c s A =
      (@inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B J
        (segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)) f s).comp
        (@inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B
          (segmentInnerBlocks.{uF, uV} T₀ n k π c) J d s) := by
  let G := segmentInnerBlocks.{uF, uV} T₀ n k π c
  let H := segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)
  have hlocal : segmentLocalReversalInStages.{uF, uV} T₀ n k π c A =
      fun i => (f i).comp (d i) := funext h
  have hM : segmentReversalInducedMap.{uF, uV} T₀ n k π c s A =
      @inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B G H (fun i => (f i).comp (d i)) s :=
    congrArg (fun l => @inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B G H l s) hlocal
  exact Eq.trans hM (inducedBlockMap_comp_center.{uF, uV} T₀ B (X := G) (Y := J) (Z := H) d f s)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem reversalStageEmbedding_range
    (T₀ : F.TopologicalData)
    (π : letI := T₀.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (c : ∀ i, Fin (k i + 1) → ℂ)
    {J : Blocks.{uF, max uF uV} T₀ B} (s : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T₀ n k π c)
    (d : ∀ i, letI := T₀.topology
      ((segmentInnerBlocks.{uF, uV} T₀ n k π c) i).representation.IntertwiningMap (J i).representation)
    (f : ∀ i, letI := T₀.topology; (J i).representation.IntertwiningMap
      ((segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)) i).representation)
    (hd : ∀ i, Function.Surjective (d i))
    (h : ∀ i, segmentLocalReversalInStages.{uF, uV} T₀ n k π c A i = (f i).comp (d i)) :
    (reversalStageEmbedding.{uF, uV} n k T₀ π c f s).range =
      (segmentReversalMapInStages.{uF, uV} T₀ n k π c s A).range := by
  let G := segmentInnerBlocks.{uF, uV} T₀ n k π c
  let H := segmentInnerBlocks.{uF, uV} T₀ n k π (fun i j => c i j.rev)
  let P := segmentInductionStages.{uF, uV} T₀ n k π c s
  let Q := (segmentReverseInductionStages.{uF, uV} T₀ n k π c s).symm.toIntertwiningMap
  let D := @inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B G J d s
  let E := @inducedBlockMap.{uF, max uF uV} p _ F T₀ _ B J H f s
  let M := segmentReversalInducedMap.{uF, uV} T₀ n k π c s A
  have hM : M = E.comp D := segmentReversalInducedMap_eq_comp.{uF, uV} n k T₀ π c s A d f h
  have hD : Function.Surjective D :=
    @inducedBlockMap_surjective.{uF, max uF uV} p _ F T₀ _ B G J d hd s
  have hrange : (Q.comp E).range = (Q.comp (M.comp P.toIntertwiningMap)).range :=
    range_of_factorization P Q D E M hM hD
  exact hrange

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredReversalEmbedding_range
    {J : Blocks.{uF, max uF uV} T B} (s : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k δ a)
    (d : ∀ i, letI := (T).topology
      ((segmentInnerBlocks.{uF, uV} T n k δ a) i).representation.IntertwiningMap (J i).representation)
    (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (hd : ∀ i, Function.Surjective (d i))
    (h : ∀ i, segmentLocalReversalInStages.{uF, uV} T n k δ a A i =
      (centeredStageInclusion.{uF, uV} n k δ i (b i)).comp (d i)) :
    (centeredReversalEmbedding.{uF, uV} n k δ b s).range =
      (segmentReversalMapInStages.{uF, uV} T n k δ a s A).range :=
  reversalStageEmbedding_range.{uF, uV} n k T δ a s A d
    (fun i => centeredStageInclusion.{uF, uV} n k δ i (b i)) hd h

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem exists_centeredReversalEmbedding_range
    {J : Blocks.{uF, max uF uV} T B} (s : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k δ a)
    (hA : ∀ i, letI := (T).topology
      Nonempty ((A i).range.toRepresentation.Equiv (J i).representation)) :
    ∃ b : ∀ i, CenteredSegmentInclusion n k δ J i,
      (∀ i, Function.Injective (b i)) ∧
      (centeredReversalEmbedding.{uF, uV} n k δ b s).range =
        (segmentReversalMapInStages.{uF, uV} T n k δ a s A).range := by
  let f (i : Fin m) : CenteredStageFactorization.{uF, uV} n k δ J A i :=
    Classical.choice (nonempty_centeredStageFactorization.{uF, uV} n k δ A i (hA i))
  refine ⟨fun i => (f i).inclusion, fun i => (f i).injective_inclusion, ?_⟩
  exact centeredReversalEmbedding_range.{uF, uV} n k δ s A (fun i => (f i).quotient)
    (fun i => (f i).inclusion) (fun i => (f i).surjective_quotient) (fun i => (f i).factor)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The centered segment reversal factorization identifies the image of the
coarse Speh induction and completes the descent of the normalized operator. -/
theorem normalizedHolomorphicAt_of_centeredSegmentReversalFactorization
    {ψ : letI := (T).topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ}
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i < j → -1 < (s i - s j).re)
    (σ : Equiv.Perm (Fin m)) (A : SegmentLocalReversal.{uF, uV} T n k δ a)
    (hA : ∀ i, letI := (T).topology
      Nonempty ((A i).range.toRepresentation.Equiv (J i).representation))
    (hfactor : ∀ A₂,
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν («B» := S) r ρ)
        (segmentParameter k)) s A₂ → A₂ = segmentReversalMapInStages.{uF, uV} T n k δ a s A) :
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  obtain ⟨b, hb, hR⟩ := exists_centeredReversalEmbedding_range.{uF, uV} n k δ s A hA
  obtain ⟨w', hw'⟩ := exists_sort_segmentParameter n k s
  let R := centeredReversalEmbedding.{uF, uV} n k δ b s
  let rangeOf (X : InducedMap T S ρ (segmentParameter k s) revBlocks (revParameter s)) :=
    X.range
  have hValueRange (A₂ : InducedMap T S ρ (segmentParameter k s) revBlocks (revParameter s))
      (hA₂ : IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation F ψ ν («B» := S) r ρ) (segmentParameter k)) s A₂) :
      R.range = A₂.range :=
    hR.trans (congrArg rangeOf (hfactor A₂ hA₂)).symm
  exact normalizedHolomorphicAt_of_unsortedSegmentReversalImage.{uF, uV}
    (n := n) (k := k) (ν := ν) (σ := σ) (w' := w') δ
    hImage hDiagram J hJ s hs hw' b hb (reversalRegroup.{uF, uV} n k δ) (reversalEntries n k δ)
    (reversalEntries_heq n k δ) (reversalRegroup_tprod.{uF, uV} n k δ)
    R (centeredReversalEmbedding_eval.{uF, uV} n k δ b s) hValueRange

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem normalizedHolomorphicAt_of_centeredNormalizedReversal
    {ψ : letI := (T).topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ}
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i < j → -1 < (s i - s j).re)
    (σ : Equiv.Perm (Fin m)) :
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  have hlocal (i : Fin m) : ∃ P,
      IsNormalizedPresentation F ψ ν («B» := segmentRefinement n k i) Fin.revPerm
        (segmentLocalBlocks.{uF, uV} T n k δ i) P ∧ P.IsRegularAt (a i) ∧
      letI := (T).topology
      Nonempty ((P.value (a i)).range.toRepresentation.Equiv (J i).representation) := by
    obtain ⟨A, ⟨P, hP, hp, rfl⟩, hRange⟩ :=
      centeredSegmentDatum_exists_normalizedImage.{uF, uV} (n := n) (k := k) (J := J)
        ψ ν δ hImage hJ i
    exact ⟨P, hP, hp, hRange⟩
  choose Q hQ hq hRange using hlocal
  let A : SegmentLocalReversal.{uF, uV} T n k δ a := fun i => (Q i).value (a i)
  have hδ : letI := (T).topology; ∀ i, (δ i).IsAdmissible :=
    fun i => (hJ i).1.2.2.isAdmissible
  obtain ⟨D, E, d, e₀, _, _, hd, he, hcomp⟩ :=
    exists_segmentReversal_factorization.{uF, uV} T n k δ a A J hRange
  refine normalizedHolomorphicAt_of_centeredSegmentReversalFactorization.{uF, uV}
    n k δ (ν := ν) hImage hDiagram J hJ s hs σ A hRange ?_
  intro A₂ hA₂
  obtain ⟨L, ⟨P, hP, hRest⟩, hsL, rfl⟩ := hA₂
  let M := fun t => segmentReversalMapInStages.{uF, uV} T n k δ a t A
  have hFixed (t) (f : induced T S ρ (segmentParametersWithOffsets k a t)) :
      compactRestriction (M t f) = (e₀.comp d) (compactRestriction f) := by
    rw [show M t = (E t).comp (D t) from hcomp t, Representation.IntertwiningMap.comp_apply]
    exact (he t (D t f)).trans (congrArg e₀ (hd t f))
  have hAmbient (t) (ht : P.IsRegularAt (segmentParametersWithOffsets k a t)) :
      P.value (segmentParametersWithOffsets k a t) = M t :=
    segmentReversal_value_eq.{uF, uV} (ψ := ψ) (ν := ν) (n := n) (k := k) (π := δ)
      (t := t) (hπ := hδ) (P := P) (Q := Q) (hP := hP) (hQ := hQ) a ht hq
  exact P.value_eq_fixedChart_of_isRestrictionOf L hRest M (e₀.comp d) hFixed hAmbient hsL

/-- The square-integrable diagram and the Langlands quotient image imply the
holomorphy and nonvanishing theorem for Speh blocks. -/
theorem spehBlockHolomorphy_of_squareIntegrableSegmentDiagram
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV}) :
    SpehBlockHolomorphyStatement.{uF, uV} := by
  apply spehBlockHolomorphy_of_centeredSegments
  intro p hp F ψ ν m n k δ J hJ s hs σ
  exact normalizedHolomorphicAt_of_centeredNormalizedReversal.{uF, uV} n k δ (ν := ν)
    hImage hDiagram J hJ s hs σ

end Langlands.NormalizedIntertwining
