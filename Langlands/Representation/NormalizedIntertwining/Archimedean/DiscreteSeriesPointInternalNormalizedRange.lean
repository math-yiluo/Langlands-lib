import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalNormalized
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedSliceRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness

/-! # Range of a normalized internal permutation on coarse compact slices -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor MeasureTheory
open private retargetMap retargetMap_apply_coe from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- For a normalized internal permutation of discrete series, its range is
the space of target functions with slices in the product span of the inner ranges. -/
def DiscreteSeriesInternalNormalizedRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i)),
    (∀ i j, ((δ i) j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S ((δ i) j) x) →
    ∀ (s : Fin B.length → ℂ) (v : ∀ i, Fin (R i).length → ℂ),
    let R' : BlockRefinement B := fun i => permutedShape (B := R i) (σ i)
    let w := internalRefinementPermutation B R σ
    let θ := complexRefinedParameter B R v s
    let δ' : ∀ i, Blocks F (R' i) := fun i => permutedBlocks (σ i) (δ i)
    let v' : ∀ i, Fin (R' i).length → ℂ := fun i => permutedParameter (σ i) (v i)
    ∀ (A : InducedMap (flattenedBlocks δ) θ (permutedBlocks w (flattenedBlocks δ))
        (permutedParameter w θ))
      (Q : ∀ i, InternalRefinementMap σ δ v i),
      IsNormalizedValue S a w (flattenedBlocks δ) θ A →
      (∀ i, IsNormalizedValue S a (σ i) (δ i) (v i) (Q i)) →
      ∀ g : GeneralLinear N F → ℂ,
        (∃ f, (A.val f).val = g) ↔
          g ∈ inducedKFinite (flattenedBlocks δ') (complexRefinedParameter B R' v' s) ∧
          ∀ k : unitaryCompact F N, slice B s g k.val ∈ leviSpan (refinedInnerFunctionRange Q)

set_option maxHeartbeats 4800000 in
private theorem discreteSeriesInternalNormalizedRangeFor_of_parameter
    (S : ParameterSystem F) (κ : ∀ N, CompactFactor F N)
    (hμ : ∀ a, SigmaFinite (S.selfDualMeasure a).measure) (hRange : RefinedSliceRangeFor F)
    (hParameter : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ x : ℝ, IsDiscreteSeriesBlock S b x) →
      ∀ p q, S.IsParameter b p → S.IsParameter b q → p = q) :
    DiscreteSeriesInternalNormalizedRangeFor F S := by
  intro a N B R σ δ hδ s v R' w θ δ' v' A Q hA hQ g
  let _ : SigmaFinite (S.selfDualMeasure a).measure := hμ a
  let e := B.flattenBlockEquiv R
  let t : InternalRefinementParameters R := fun p => v p.1 p.2
  obtain ⟨P, ⟨d, P₀, hd, hP₀, hP⟩, hPreg, rfl⟩ := hA
  choose Pᵢ hPi hPireg hQi using hQ
  choose dᵢ P₀ᵢ hdi hP₀i hNorm using hPi
  have hdEq (j : Fin (B.flatten R).length) : d j = dᵢ (e.symm j).1 (e.symm j).2 := by
    let p := e.symm j
    exact hParameter (δ p.1 p.2) (hδ p.1 p.2).1 (hδ p.1 p.2).2
      (d j) (dᵢ p.1 p.2) (hd j) (hdi p.1 p.2)
  have hP' : ∀ z, (normalizingNumerator S w (fun j => dᵢ (e.symm j).1 (e.symm j).2) z *
      P₀.den z) • P.num z =
      (P.den z * normalizingDenominator S w (fun j => dᵢ (e.symm j).1 (e.symm j).2) a z) •
        P₀.num z := fun z => by simpa only [← funext hdEq] using hP z
  have hAd (i : Fin B.length) (j : Fin (R i).length) : IsAdmissibleGKModule ((δ i) j).gkRep :=
    (hδ i j).1.2
  have hAd' (i : Fin B.length) (j : Fin (R' i).length) :
      IsAdmissibleGKModule ((δ' i) j).gkRep := hAd i ((σ i)⁻¹ j)
  have hshape : permutedShape (B := B.flatten R) w = B.flatten R' := by
    change (B.flatten R).permute w⁻¹ = B.flatten R'
    rw [internalRefinementPermutation_inv]
    exact permute_flatten_internalRefinementPermutation B R (fun i => (σ i)⁻¹)
  have hindex (i : Fin B.length) (j : Fin (R i).length) :
      w⁻¹ (e ⟨i, j⟩) = e ⟨i, (σ i)⁻¹ j⟩ := by
    rw [internalRefinementPermutation_inv, internalRefinementPermutation_apply]
  have hblocks : HEq (permutedBlocks w (flattenedBlocks δ)) (flattenedBlocks δ') := by
    refine Function.hfunext rfl fun j j' hj => ?_
    cases hj
    obtain ⟨⟨i, p⟩, rfl⟩ := e.surjective j
    change HEq ((fun q : Σ l, Fin (R l).length => δ q.1 q.2) (e.symm (w⁻¹ (e ⟨i, p⟩))))
      ((fun q : Σ l, Fin (R l).length => δ' q.1 q.2) (e.symm (e ⟨i, p⟩)))
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have hparam : HEq (permutedParameter w θ) (complexRefinedParameter B R' v' s) := by
    apply heq_of_eq
    funext j
    obtain ⟨⟨i, p⟩, rfl⟩ := e.surjective j
    change (fun q : Σ l, Fin (R l).length => s q.1 + v q.1 q.2)
      (e.symm (w⁻¹ (e ⟨i, p⟩))) =
      (fun q : Σ l, Fin (R l).length => s q.1 + v' q.1 q.2) (e.symm (e ⟨i, p⟩))
    rw [hindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  let U := retargetMap hshape hblocks hparam (P.value θ)
  have hU (f : inducedKFinite (flattenedBlocks δ) θ) :
      (U.val f).val = ((P.value θ).val f).val :=
    retargetMap_apply_coe hshape hblocks hparam (P.value θ) f
  have hAction (f : inducedKFinite (flattenedBlocks δ) θ) (k : unitaryCompact F N) :
      slice B s (U.val f).val k.val =
        tensorOp (extendRefinedInnerIntertwiner Q) (slice B s f.val k.val) := by
    rw [hU, show Q = fun i => (Pᵢ i).value (v i) from funext hQi]
    exact internalRefinementNormalizedSlice F S a N B R σ δ dᵢ P P₀ Pᵢ P₀ᵢ
      hP₀ hP₀i hP' hNorm (exists_normalizingNumerator_ne_zero_of_entire S w _) s t
      hPreg hPireg f k (complexGroupedCompactSlices δ s v (fun i => κ (B.size i)) hAd f k)
  have hR := hRange N B R R' (κ N) (fun i => κ (B.size i)) δ δ' v v' hAd hAd' s Q U.val hAction
  constructor
  · rintro ⟨f, rfl⟩
    have hg : (U.val f).val ∈ inducedKFinite (flattenedBlocks δ') (complexRefinedParameter B R' v' s) ∧
        ∀ k : unitaryCompact F N, slice B s (U.val f).val k.val ∈ leviSpan (refinedInnerFunctionRange Q) :=
      ⟨(U.val f).property, (hR (U.val f)).mp (LinearMap.mem_range_self U.val f)⟩
    exact (hU f) ▸ hg
  · rintro ⟨hg, hs⟩
    obtain ⟨f, hf⟩ := (hR ⟨g, hg⟩).mpr hs
    exact ⟨f, (hU f).symm.trans (congrArg Subtype.val hf)⟩

/-- The internal normalized range criterion over both archimedean fields. -/
def DiscreteSeriesInternalNormalizedRangeStatement : Prop :=
  DiscreteSeriesInternalNormalizedRangeFor ℝ realParameterSystem ∧
  DiscreteSeriesInternalNormalizedRangeFor ℂ complexParameterSystem

theorem discreteSeriesInternalNormalizedRange : DiscreteSeriesInternalNormalizedRangeStatement := by
  constructor
  · refine discreteSeriesInternalNormalizedRangeFor_of_parameter realParameterSystem realCompactFactor
      (fun _ => inferInstance) refinedSliceRange.1 ?_
    intro d b hB h p q hp hq
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    have hList (l : List realParameterSystem.Param) (hl : realParameterSystem.IsParameter b l) :
        l = [δ] := by
      apply List.perm_singleton.mp
      refine (realLanglandsParameter_perm_of_tempered hB hδ hl (fun x hx => ?_)).symm
      obtain rfl := List.mem_singleton.mp hx
      exact hUnitary.1
    exact (hList p hp).trans (hList q hq).symm
  · refine discreteSeriesInternalNormalizedRangeFor_of_parameter complexParameterSystem complexCompactFactor
      (fun _ => inferInstance) refinedSliceRange.2 ?_
    intro d b hb h p q hp hq
    obtain ⟨_, δ, hδ, _, _⟩ := h
    exact (List.perm_singleton.mp (complexLanglandsParameter_perm hb hp hδ)).trans
      (List.perm_singleton.mp (complexLanglandsParameter_perm hb hq hδ)).symm

end Langlands.NormalizedIntertwining.Archimedean
