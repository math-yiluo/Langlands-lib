import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

/-! # Realization of the real discrete series segment reversal -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor BlockShape

open private retargetChart retargetMap retargetMap_apply_coe retargetMap_chart
  reversal_flattenedBlocks_heq reversal_refinedParameter extended_innerReversal_comp
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalImage

open private ReversalRealized reversalRealized_transport quotientOffsets_fineParameter
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "PS" => realParameterSystem

variable {m : ℕ}

set_option maxHeartbeats 3200000 in
private theorem realInnerQuotient (a : ℝˣ) (n k : Fin m → ℕ) (π : ∀ i, Block ℝ (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π i) x)
    (x : Fin m → ℝ) (J : Blocks ℝ (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) :
    let v := segmentQuotientOffsets k x
    ∀ i : Fin m, ∃ (P : SegmentInnerReversalPresentation n k π i)
      (q : RefinementToBlockMap (S := segmentRefinement n k) (segmentInnerData n k π) v J i)
      (T : BlockToRefinementMap (S := reversedSegmentRefinement n k) J (reversedSegmentInnerData n k π)
        (reversedSegmentOffsets k v) i),
      IsNormalizedPresentation (B := segmentRefinement n k i)
        PS a Fin.revPerm (segmentInnerData n k π i) P ∧
      P.IsRegularAt (fun j => (v i j : ℂ)) ∧ Function.Surjective q.val ∧ Function.Injective T.val ∧
      (P.value (fun j => (v i j : ℂ))).val = T.val.comp q.val := by
  intro v i
  let R := segmentRefinement n k i
  let δ := segmentInnerData n k π i
  let t (j : Fin (k i + 1)) := (v i j : ℂ)
  have ht : StrictAnti (fun j => (t j).re) := by
    intro p q hpq
    have h : (p.val : ℝ) < (q.val : ℝ) := by exact_mod_cast hpq
    change (↑(v i q) : ℂ).re < (↑(v i p) : ℂ).re
    simp only [Complex.ofReal_re, v, segmentQuotientOffsets]
    exact sub_lt_sub_left h _
  have hcone (p) (hp : p ∈ permutationInversions R.length Fin.revPerm) : 0 < (t p.1 - t p.2).re := by
    rw [Complex.sub_re]
    exact sub_pos.mpr (ht ((mem_permutationInversions_iff _ _ _).mp hp).1)
  have hHol : IsNormalizedHolomorphicAt (B := R) PS a Fin.revPerm δ t :=
    realDiscreteSeriesClosedConeHolomorphy a _ R δ (fun _ => hπ i) 1 Fin.revPerm t
      (fun p hp => (hcone p hp).le)
  obtain ⟨P, hP, hPreg⟩ := hHol
  let A := P.value t
  have hAval : IsNormalizedValue PS a Fin.revPerm δ t A := ⟨P, hP, hPreg, rfl⟩
  have hAne := realDiscreteStrictNonvanishing a _ R δ (fun _ => hπ i) Fin.revPerm t hcone A hAval
  obtain ⟨q, hq, hqs⟩ := (hJ i).2
  have hqProper : LinearMap.ker q ≠ ⊤ := by
    let _ : Nontrivial (J i).KFinite := (hJ i).1.1.1
    obtain ⟨y, hy⟩ := exists_ne (0 : (J i).KFinite)
    obtain ⟨f, hf⟩ := hqs y
    intro h
    rw [LinearMap.ker_eq_top.mp h, LinearMap.zero_apply] at hf
    exact hy hf.symm
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  have hSub := reverseInducedKernel.1 _ R δ (fun _ => hπ i) t ht.antitone A
    (LinearMap.ker q) (isGKSubmodule_ker_of_intertwine hqK hqL) hqProper
  let e := ((LinearMap.ker q).liftQ A.val hSub).comp (q.quotKerEquivOfSurjective hqs).symm.toLinearMap
  have he (f : inducedKFinite δ t) : e (q f) = A.val f := by
    change (LinearMap.ker q).liftQ A.val hSub ((q.quotKerEquivOfSurjective hqs).symm (q f)) = A.val f
    erw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.property
  have heGK : e ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
      (inducedRep (permutedBlocks Fin.revPerm δ) (permutedParameter (B := R) Fin.revPerm t))
      (inducedLie (permutedBlocks Fin.revPerm δ) (permutedParameter (B := R) Fin.revPerm t)) := by
    rw [HarishChandraPair.mem_coefficientIntertwiners]
    constructor
    · intro l y
      obtain ⟨f, rfl⟩ := hqs y
      calc
        _ = e (q (inducedRep (B := R) δ t l f)) := congrArg e (hqK l f).symm
        _ = A.val (inducedRep (B := R) δ t l f) := he _
        _ = _ := (hAK l f).trans (congrArg _ (he f).symm)
    · intro X y
      obtain ⟨f, rfl⟩ := hqs y
      calc
        _ = e (q (inducedLie (B := R) δ t X f)) := congrArg e (hqL X f).symm
        _ = A.val (inducedLie (B := R) δ t X f) := he _
        _ = _ := (hAL X f).trans (congrArg _ (he f).symm)
  have heNonzero : e ≠ 0 := by
    intro hz
    apply hAne
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    rw [← he f, hz, LinearMap.zero_apply]
    rfl
  exact ⟨P, ⟨q, hq⟩, ⟨e, heGK⟩, hP, hPreg, hqs,
    injective_of_isIrreducibleGKModule heGK (hJ i).1.1 heNonzero,
    LinearMap.ext fun f => (he f).symm⟩

set_option maxHeartbeats 6200000 in
private theorem realReversalRealized (a : ℝˣ) (n k : Fin m → ℕ) (π : ∀ i, Block ℝ (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π i) x)
    (x : Fin m → ℝ) (J : Blocks ℝ (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) :
    ReversalRealized PS a (segmentBlockShape n k) (segmentShape n k) J (segmentBlocks k π)
      (fun s => segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)))
      (segmentReversal k) := by
  let C := segmentBlockShape n k
  let D := segmentShape n k
  let v := segmentQuotientOffsets k x
  let θ (s : Fin m → ℂ) := segmentFineParameter n k s (fun j => (v j.1 j.2 : ℂ))
  let w := segmentReversal k
  let ρ := segmentBlocks k π
  let R := segmentRefinement n k
  let R' := reversedSegmentRefinement n k
  let δ := segmentInnerData n k π
  let δ' := reversedSegmentInnerData n k π
  let v' := reversedSegmentOffsets k v
  let t (i : Fin m) (j : Fin (k i + 1)) := (v i j : ℂ)
  choose Q q T hQ hQreg hqs hTi hA using realInnerQuotient a n k π hπ x J hJ
  let A (i : Fin m) := (Q i).value (t i)
  have hv (i : Fin m) : Antitone (v i) := by
    intro p q hpq
    have h : (p.val : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hpq
    exact sub_le_sub_left h _
  have hd : permutedShape D w = C.flatten R' := permutedShape_segmentReversal n k
  have hδ : HEq (permutedBlocks w ρ) (flattenedBlocks (B := C) (S := R') δ') :=
    reversal_flattenedBlocks_heq n k π
  have hθ' (s : Fin m → ℂ) : HEq (permutedParameter (B := D) w (θ s)) (refinedParameter C R' v' s) :=
    heq_of_eq (reversal_refinedParameter n k v s)
  have hAdm (i : Fin C.length) (j : Fin (R i).length) : IsAdmissibleGKModule ((δ i) j).gkRep :=
    (hπ i).1.2
  obtain ⟨E', e', hE', hChart, hRange⟩ := refinedQuotientImage.1 _ C R R' (realCompactFactor _)
    (fun i => realCompactFactor (C.size i)) J δ δ' v v' hAdm (fun i _ => (hπ i).1.2) q T hqs hTi
  let E (s : Fin m → ℂ) := retargetMap hd.symm hδ.symm (hθ' s).symm (E' s)
  have hEval (s : Fin m → ℂ) (f : inducedKFinite J s) : ((E s).val f).val = ((E' s).val f).val :=
    retargetMap_apply_coe hd.symm hδ.symm (hθ' s).symm (E' s) f
  have hρ (j : Fin D.length) : (ρ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock PS (ρ j) y :=
    hπ ((segmentPosition k).symm j).1
  have hθ : Differentiable ℂ θ :=
    differentiable_pi.2 fun j => (differentiable_apply ((segmentPosition k).symm j).1).add
      (differentiable_const _)
  have hFull (s : Fin m → ℂ) : IsNormalizedHolomorphicAt (B := D) PS a w ρ (θ s) := by
    refine realDiscreteSeriesClosedConeHolomorphy a _ D ρ hρ 1 w (θ s) (fun p hp => ?_)
    change 0 ≤ (segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)) p.1 -
      segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)) p.2).re
    rw [quotientOffsets_fineParameter]
    exact zero_le_one.trans (segmentParameter_reversal_gap k _ p hp)
  refine ⟨?_, E, ⟨(retargetChart hd.symm).comp e', ?_⟩, ?_, ?_⟩
  · intro s
    obtain ⟨P, hP, hPreg⟩ := hFull s
    obtain ⟨U, hU, hUreg, _⟩ := exists_restricted_regular (IsNormalizedPresentation (B := D) PS a w ρ)
      θ hθ P hP s hPreg
    exact ⟨U, hU, hUreg⟩
  · intro s f
    exact (retargetMap_chart hd.symm hδ.symm (hθ' s).symm (E' s) f).trans
      (congrArg (retargetChart hd.symm) (hChart s f))
  · intro s f g h
    apply hE' s
    apply Subtype.ext
    exact (hEval s f).symm.trans ((congrArg Subtype.val h).trans (hEval s g))
  · intro s B hB
    obtain ⟨U, hU, hUreg, rfl⟩ := hB
    obtain ⟨P, hP, hPreg⟩ := hFull s
    have hEq : U.value s = P.value (θ s) :=
      discreteSeriesRestrictedValue.1 a _ D ρ hρ w (Fin m) θ P U hθ hP hU s hPreg hUreg
    rw [hEq]
    let W := retargetMap hd hδ (hθ' s) (P.value (θ s))
    have hW (f : inducedKFinite ρ (θ s)) : (W.val f).val = ((P.value (θ s)).val f).val :=
      retargetMap_apply_coe hd hδ (hθ' s) (P.value (θ s)) f
    have hTensor (f : inducedKFinite (flattenedBlocks δ) (refinedParameter C R v s))
        (z : unitaryCompact ℝ (∑ i, (k i + 1) * (n i + 1))) :
        slice C s (W.val f).val z.val = tensorOp (fun i =>
          (extendBlockToRefinement T i).comp (extendBlockCoefficientMap (refinementToBlockCoefficients q) i))
            (slice C s f.val z.val) := by
      rw [hW f]
      have h := discreteSeriesReversalSlice.1 a m n k π hπ v hv s P Q hP hQ hPreg hQreg f z
      refine h.trans (tensorOp_eq_of_eqOn ?_
        (groupedAdmissibleCompactSlices ℝ _ C R δ s v (fun i => realCompactFactor (C.size i)) hAdm f z))
      exact fun i f hf => extended_innerReversal_comp n k π v J A q T hA i ⟨f, hf⟩
    have hRealized := hRange s W hTensor
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      have hm : (E' s).val g ∈ LinearMap.range W.val := by
        rw [hRealized]
        exact LinearMap.mem_range_self _ _
      obtain ⟨h, hh⟩ := hm
      exact ⟨h, Subtype.ext ((hW h).symm.trans ((congrArg Subtype.val hh).trans (hEval s g).symm))⟩
    · rintro ⟨g, rfl⟩
      have hm : W.val g ∈ LinearMap.range (E' s).val := by
        rw [← hRealized]
        exact LinearMap.mem_range_self _ _
      obtain ⟨h, hh⟩ := hm
      exact ⟨h, Subtype.ext ((hEval s h).trans ((congrArg Subtype.val hh).trans (hW g)))⟩

/-- Realization of the reversal image in the real discrete series segment diagram. -/
def RealDiscreteSeriesSegmentRealizationStatement : Prop :=
  DiscreteSeriesSegmentRealizationFor ℝ PS

set_option maxHeartbeats 4000000 in
theorem realDiscreteSeriesSegmentRealization : RealDiscreteSeriesSegmentRealizationStatement := by
  intro a m n k π hπ x J hJ w' μ D C w π' lam' D₂ ρ lam D₃ wρ wlam H₂
  let θ (s : Fin m → ℂ) := segmentFineParameter n k s
    (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ))
  have hD : D₂ = D := permutedShape_reverse D w'⁻¹
  have hρ : HEq ρ (segmentBlocks k π) := permutedBlocks_reverse_heq D w'⁻¹ (segmentBlocks k π)
  have hθ (s : Fin m → ℂ) : lam s = θ s :=
    (eq_of_heq (permutedParameter_reverse_heq D w'⁻¹ (segmentParameter k (μ s)))).trans
      (quotientOffsets_fineParameter n k x s).symm
  exact reversalRealized_transport hD.symm hρ.symm (heq_of_eq (funext hθ)).symm HEq.rfl
    (realReversalRealized a n k π hπ x J hJ)

end Langlands.NormalizedIntertwining.Archimedean
