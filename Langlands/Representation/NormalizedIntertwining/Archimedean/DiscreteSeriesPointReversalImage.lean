import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDiscreteReversalSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInnerQuotient

/-!
# Image of simultaneous reversal in segment order

The compact tensor formula for normalized reversal and the individual
Langlands quotient factorizations give the simultaneous reversal image by
induction in stages.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N m : ℕ} {B C D : BlockShape N}

private def retargetChart (h : C = D) : CompactChart F C →ₗ[ℂ] CompactChart F D := by
  subst D
  exact LinearMap.id

variable {π : Blocks F B} {s : Fin B.length → ℂ}
  {δ : Blocks F C} {δ' : Blocks F D} {t : Fin C.length → ℂ} {t' : Fin D.length → ℂ}

private def retargetMap (h : C = D) (hδ : HEq δ δ') (ht : HEq t t')
    (A : InducedMap π s δ t) : InducedMap π s δ' t' := by
  subst D
  cases eq_of_heq hδ
  cases eq_of_heq ht
  exact A

private theorem retargetMap_apply_coe (h : C = D) (hδ : HEq δ δ') (ht : HEq t t')
    (A : InducedMap π s δ t) (f : inducedKFinite π s) :
    ((retargetMap h hδ ht A).val f).val = (A.val f).val := by
  subst D
  cases eq_of_heq hδ
  cases eq_of_heq ht
  rfl

private theorem retargetMap_chart (h : C = D) (hδ : HEq δ δ') (ht : HEq t t')
    (A : InducedMap π s δ t) (f : inducedKFinite π s) :
    compactRestriction ((retargetMap h hδ ht A).val f) =
      retargetChart h (compactRestriction (A.val f)) := by
  subst D
  cases eq_of_heq hδ
  cases eq_of_heq ht
  rfl

variable (n k : Fin m → ℕ)

private theorem reversal_flattenedBlocks_heq (π : ∀ i, Block F (n i + 1)) :
    HEq (permutedBlocks (segmentReversal k) (segmentBlocks k π))
      (flattenedBlocks (B := segmentBlockShape n k) (S := reversedSegmentRefinement n k)
        (reversedSegmentInnerData n k π)) := by
  refine Function.hfunext rfl fun j j' hj => ?_
  cases hj
  change HEq (π ((segmentPosition k).symm ((segmentReversal k).symm j)).1)
    (π ((segmentPosition k).symm j).1)
  apply congr_arg_heq π
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  simp

private theorem reversal_refinedParameter (v : ∀ i, Fin (k i + 1) → ℝ) (s : Fin m → ℂ) :
    permutedParameter (B := segmentShape n k) (segmentReversal k)
      (segmentFineParameter n k s (fun j => (v j.1 j.2 : ℂ))) =
    refinedParameter (segmentBlockShape n k) (reversedSegmentRefinement n k)
      (reversedSegmentOffsets k v) s := by
  funext j
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  let e := segmentPosition k
  change (fun q : Σ l, Fin (k l + 1) => s q.1 + (v q.1 q.2 : ℂ))
      (e.symm ((segmentReversal k).symm (e ⟨i, c⟩))) =
    (fun q : Σ l, Fin (k l + 1) => s q.1 + (v q.1 (Fin.revPerm.symm q.2) : ℂ))
      (e.symm (e ⟨i, c⟩))
  rw [segmentReversal_symm, show segmentReversal k (e ⟨i, c⟩) = e ⟨i, c.rev⟩ from
    segmentReversal_position k i c, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 2600000 in
private theorem extended_innerReversal_comp (π : ∀ i, Block F (n i + 1))
    (v : ∀ i, Fin (k i + 1) → ℝ) (J : Blocks F (segmentBlockShape n k))
    (A : ∀ i, SegmentInnerReversalMap n k π (fun i j => (v i j : ℂ)) i)
    (q : ∀ i, RefinementToBlockMap (S := segmentRefinement n k) (segmentInnerData n k π) v J i)
    (T : ∀ i, BlockToRefinementMap (S := reversedSegmentRefinement n k) J (reversedSegmentInnerData n k π)
      (reversedSegmentOffsets k v) i)
    (h : ∀ i, (A i).val = (T i).val.comp (q i).val)
    (i : Fin m) (f : inducedKFinite (segmentInnerData n k π i) (fun j => (v i j : ℂ))) :
    extendSegmentInnerReversal n k π (fun i j => (v i j : ℂ)) A i f.val =
      ((extendBlockToRefinement T i).comp (extendBlockCoefficientMap (refinementToBlockCoefficients q) i)) f.val := by
  let e := normalizedInductionBlockEquiv (segmentInnerData n k π i) (fun j => (v i j : ℂ))
  let g := e.symm f
  have hg : g.val = f.val := by
    calc
      g.val = (e g).val := rfl
      _ = f.val := congrArg Subtype.val (e.apply_symm_apply f)
  have hq : extendBlockCoefficientMap (refinementToBlockCoefficients q) i f.val = ((q i).val f).val := by
    calc
      _ = ((refinementToBlockCoefficients q i).val g).val := by
        exact (congrArg (extendBlockCoefficientMap (refinementToBlockCoefficients q) i) hg.symm).trans
          (extendBlockCoefficientMap_apply (refinementToBlockCoefficients q) i g)
      _ = ((q i).val (e g)).val := rfl
      _ = _ := congrArg (fun y => ((q i).val y).val) (e.apply_symm_apply f)
  change _ = extendBlockToRefinement T i (extendBlockCoefficientMap (refinementToBlockCoefficients q) i f.val)
  rw [hq, extendBlockToRefinement_apply, extendSegmentInnerReversal, extendLinear_apply]
  exact congrArg Subtype.val (LinearMap.congr_fun (h i) f)

variable [MeasurableSpace F]

set_option maxHeartbeats 4000000 in
/-- In the original fine order, one compact chart map realizes the image of
every regular normalized simultaneous reversal value. -/
def DiscreteSeriesReversalImageFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) : Prop :=
  LanglandsQuotientImageFor F S →
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    let C := segmentBlockShape n k
    let D := segmentShape n k
    let v := segmentQuotientOffsets k x
    let θ (s : Fin m → ℂ) := segmentFineParameter n k s (fun j => (v j.1 j.2 : ℂ))
    let w : Equiv.Perm (Fin D.length) := segmentReversal k
    let ρ := segmentBlocks k π
    let ρ' := permutedBlocks (B := D) w ρ
    ∃ (E : ∀ s : Fin m → ℂ, InducedMap (B := C) (B' := permutedShape D w)
          J s ρ' (permutedParameter (B := D) w (θ s)))
      (e : CompactChart F C →ₗ[ℂ] CompactChart F (permutedShape D w)),
      (∀ s, Function.Injective (E s).val) ∧
      (∀ s (f : inducedKFinite J s), compactRestriction ((E s).val f) = e (compactRestriction f)) ∧
      ∀ (s : Fin m → ℂ) (P : SegmentFullReversalPresentation n k π),
        IsNormalizedPresentation (B := D) S a w ρ P → P.IsRegularAt (θ s) →
        LinearMap.range (E s).val = LinearMap.range (P.value (θ s)).val

set_option maxHeartbeats 6400000 in
theorem discreteSeriesReversalImageFor_of_slice (S : ParameterSystem F)
    (κ : ∀ n, CompactFactor F n) (hSlice : DiscreteSeriesReversalSliceFor F S)
    (hImage : RefinedQuotientImageFor F) : DiscreteSeriesReversalImageFor F S := by
  intro hL a m n k π hπ x J hJ C D v θ w ρ ρ'
  let R := segmentRefinement n k
  let R' := reversedSegmentRefinement n k
  let δ := segmentInnerData n k π
  let δ' := reversedSegmentInnerData n k π
  let v' := reversedSegmentOffsets k v
  let t (i : Fin m) (j : Fin (k i + 1)) := (v i j : ℂ)
  choose Q q T hQ hQreg hqs hTi hA using discreteSeriesInnerQuotient F S hL a m n k π hπ x J hJ
  let A (i : Fin m) := (Q i).value (t i)
  have hv (i : Fin m) : Antitone (v i) := by
    intro p q hpq
    have h : (p.val : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hpq
    exact sub_le_sub_left h _
  have hd : permutedShape D w = C.flatten R' := permutedShape_segmentReversal n k
  have hδ : HEq (permutedBlocks w ρ) (flattenedBlocks (B := C) (S := R') δ') :=
    reversal_flattenedBlocks_heq n k π
  have hθ (s : Fin m → ℂ) : HEq (permutedParameter (B := D) w (θ s)) (refinedParameter C R' v' s) :=
    heq_of_eq (reversal_refinedParameter n k v s)
  have hAdm (i : Fin C.length) (j : Fin (R i).length) : IsAdmissibleGKModule ((δ i) j).gkRep :=
    (hπ i).1.2
  obtain ⟨E', e', hE', hChart, hRange⟩ := hImage _ C R R' (κ _) (fun i => κ (C.size i)) J δ δ'
    v v' hAdm (fun i _ => (hπ i).1.2) q T hqs hTi
  let E (s : Fin m → ℂ) := retargetMap hd.symm hδ.symm (hθ s).symm (E' s)
  have hEval (s : Fin m → ℂ) (f : inducedKFinite J s) : ((E s).val f).val = ((E' s).val f).val :=
    retargetMap_apply_coe hd.symm hδ.symm (hθ s).symm (E' s) f
  refine ⟨E, (retargetChart hd.symm).comp e', ?_, ?_, ?_⟩
  · intro s f g h
    apply hE' s
    apply Subtype.ext
    exact (hEval s f).symm.trans ((congrArg Subtype.val h).trans (hEval s g))
  · intro s f
    exact (retargetMap_chart hd.symm hδ.symm (hθ s).symm (E' s) f).trans
      (congrArg (retargetChart hd.symm) (hChart s f))
  · intro s P hP hPreg
    let U := retargetMap hd hδ (hθ s) (P.value (θ s))
    have hU (f : inducedKFinite ρ (θ s)) : (U.val f).val = ((P.value (θ s)).val f).val :=
      retargetMap_apply_coe hd hδ (hθ s) (P.value (θ s)) f
    have hTensor (f : inducedKFinite (flattenedBlocks δ) (refinedParameter C R v s))
        (z : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))) :
        slice C s (U.val f).val z.val = tensorOp (fun i =>
          (extendBlockToRefinement T i).comp (extendBlockCoefficientMap (refinementToBlockCoefficients q) i))
            (slice C s f.val z.val) := by
      rw [hU f]
      have h := hSlice a m n k π hπ v hv s P Q hP hQ hPreg hQreg f z
      refine h.trans (tensorOp_eq_of_eqOn ?_
        (groupedAdmissibleCompactSlices F _ C R δ s v (fun i => κ (C.size i)) hAdm f z))
      exact fun i f hf => extended_innerReversal_comp n k π v J A q T hA i ⟨f, hf⟩
    have hRealized := hRange s U hTensor
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      have hm : (E' s).val g ∈ LinearMap.range U.val := by
        rw [hRealized]
        exact LinearMap.mem_range_self _ _
      obtain ⟨h, hh⟩ := hm
      exact ⟨h, Subtype.ext ((hU h).symm.trans ((congrArg Subtype.val hh).trans (hEval s g).symm))⟩
    · rintro ⟨g, rfl⟩
      have hm : U.val g ∈ LinearMap.range (E' s).val := by
        rw [← hRealized]
        exact LinearMap.mem_range_self _ _
      obtain ⟨h, hh⟩ := hm
      exact ⟨h, Subtype.ext ((hEval s h).trans ((congrArg Subtype.val hh).trans (hU g)))⟩

/-- The realization of the ordered simultaneous reversal image from the
Langlands quotient image assertion over the two archimedean fields. -/
def DiscreteSeriesReversalImageStatement : Prop :=
  DiscreteSeriesReversalImageFor ℝ realParameterSystem ∧ DiscreteSeriesReversalImageFor ℂ complexParameterSystem

theorem discreteSeriesReversalImage : DiscreteSeriesReversalImageStatement :=
  ⟨discreteSeriesReversalImageFor_of_slice realParameterSystem realCompactFactor
      discreteSeriesReversalSlice.1 refinedQuotientImage.1,
    discreteSeriesReversalImageFor_of_slice complexParameterSystem complexCompactFactor
      discreteSeriesReversalSlice.2 refinedQuotientImage.2⟩

end Langlands.NormalizedIntertwining.Archimedean
