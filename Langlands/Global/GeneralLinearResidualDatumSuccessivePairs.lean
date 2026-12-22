import Langlands.Global.GeneralLinearResidualDatumSuffixBound
import Langlands.Global.GeneralLinearResidualDatumCommonClass
import Langlands.Global.GeneralLinearResidualDatumReflection
import Langlands.Global.GeneralLinearResidualDatumOrderedRegular

/-! # Successive unit gaps or repeated half-steps -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry Set Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
open DatumGramContour (sourceLabels)
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}

/-- Two ordered matching pairs whose index intervals have disjoint interiors.
They may share the end of the first and the start of the second. -/
def HasSuccessiveUnitPairs (L : Fin b → α) (s : Fin b → ℂ) : Prop :=
  ∃ p ∈ matchedUnitPairs L s, ∃ q ∈ matchedUnitPairs L s, p.2 ≤ q.1

/-- Two copies each of a parameter of real part one half and of its
translate down by one, with the two upper slots preceding the two lower ones. -/
def HasRepeatedHalfStep (s : Fin b → ℂ) : Prop :=
  ∃ i j k l : Fin b, i < j ∧ j < k ∧ k < l ∧ s i = s j ∧ s k = s l ∧
    s j - s k = 1 ∧ (s j).re = 1 / 2

/-- When there are no successive pairs, every pair crosses the cut after the
rightmost starting index. -/
theorem HasDatumResonance.exists_cut (h : HasDatumResonance L s)
    (hn : ¬ HasSuccessiveUnitPairs L s) :
    ∃ k l : Fin b, (k,l) ∈ matchedUnitPairs L s ∧
      ∀ p ∈ matchedUnitPairs L s, p.1 ≤ k ∧ k < p.2 := by
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨⟨k,l⟩,hm,hmax⟩ := Finset.exists_max_image (matchedUnitPairs L s) Prod.fst
    ⟨(i,j),mem_matchedUnitPairs.mpr hij⟩
  exact ⟨k,l,hm,fun p hp => ⟨hmax p hp, lt_of_not_ge fun hle => hn ⟨p,hp,(k,l),hm,hle⟩⟩⟩

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

namespace HasDatumPacketEvaluation
variable (H : HasDatumPacketEvaluation d hd S φ s) {k l : Fin b}
include H

/-- The cut separates positive from negative real parts and bisects the list. -/
theorem balanced_cut (hm : (k,l) ∈ matchedUnitPairs (sourceLabels S) s)
    (hc : ∀ p ∈ matchedUnitPairs (sourceLabels S) s, p.1 ≤ k ∧ k < p.2) :
    (∀ i, i ≤ k → 0 < (s i).re) ∧ (∀ i, k < i → (s i).re < 0) ∧
    b = 2 * (k.val + 1) := by
  have hkl : k < l := (mem_matchedUnitPairs.mp hm).1
  have hp (i : Fin b) (hi : i ≤ k) : 0 < (s i).re := by
    apply H.pos_of_no_prefix_wall i l (hi.trans_lt hkl)
    rintro ⟨j,_,h,hh,hg⟩
    exact (hc (j,h) (mem_matchedUnitPairs.mpr hg)).2.not_ge ((show h ≤ i from hh).trans hi)
  have hn (i : Fin b) (hi : k < i) : (s i).re < 0 := by
    apply H.neg_of_no_suffix_wall i k hi
    rintro ⟨j,hj,h,_,hg⟩
    exact hi.not_ge (le_trans hj (hc (j,h) (mem_matchedUnitPairs.mpr hg)).1)
  refine ⟨hp,hn,?_⟩
  obtain ⟨e,he⟩ := H.reflection
  have hre (i) : (s (e i)).re = -(s i).re := by rw [he]; simp
  have heq (i) : i ≤ k ↔ k < e i := by
    constructor
    · intro hi
      by_contra! h
      linarith [hp _ hi,hp _ h,hre i]
    · intro hi
      by_contra! h
      linarith [hn _ hi,hn _ h,hre i]
  have heI : (Finset.Iic k).image e = Finset.Ioi k := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_Ioi, e.injective.eq_iff, exists_eq_right]
    exact heq j
  have hec := congrArg Finset.card heI
  rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iic, Fin.card_Ioi] at hec
  omega

/-- The gap starting just before the common cut is extremal at both ends. -/
theorem half_step_of_cut (hm : (k,l) ∈ matchedUnitPairs (sourceLabels S) s)
    (hc : ∀ p ∈ matchedUnitPairs (sourceLabels S) s, p.1 ≤ k ∧ k < p.2) :
    (s k).re = 1 / 2 ∧ (s l).re = -(1 / 2) := by
  let x : Fin b → ℝ := fun i => if i ≤ k then 1 else 0
  have hx : IsMatchedGapProfile (sourceLabels S) s x := by
    constructor
    · intro i j hij
      unfold x
      split_ifs <;> first | omega | norm_num
    · intro i j hij hL hs
      obtain ⟨hi,hj⟩ := hc (i,j) (mem_matchedUnitPairs.mpr ⟨hij,hL,hs⟩)
      change i ≤ k at hi
      change k < j at hj
      simp [x,hi,hj.not_ge]
  have h₁ := H.matched_bound hx k 1 1 (fun i => by unfold x; split_ifs <;> norm_num)
  have h₂ := H.matched_bound hx l (-1) 1 (fun i => by unfold x; split_ifs <;> norm_num)
  have hsub : (s k).re - (s l).re = 1 := congrArg Complex.re (mem_matchedUnitPairs.mp hm).2.2
  constructor <;> linarith

/-- In length at least three, absence of two successive unit gaps forces
repetition at both levels of a step centred on the imaginary axis. -/
theorem repeated_of_no_successive (hb : 3 ≤ b)
    (hn : ¬ HasSuccessiveUnitPairs (sourceLabels S) s) :
    Even b ∧ HasRepeatedHalfStep s := by
  obtain ⟨k,l,hm,hc⟩ := (H.resonance (by omega)).exists_cut hn
  obtain ⟨_,hneg,hb'⟩ := H.balanced_cut hm hc
  obtain ⟨hr,hl⟩ := H.half_step_of_cut hm hc
  refine ⟨⟨k.val + 1, by omega⟩,?_⟩
  have hcard : 1 < (suffixUnitPairs (sourceLabels S) s k).card := by
    by_contra! h
    exact (H.strict_suffix_bound k ⟨⟨0,by omega⟩,show 0 < k.val by omega⟩ h).ne hr
  obtain ⟨⟨j,t⟩,ht,hne⟩ := Finset.exists_mem_ne hcard (k,l)
  obtain ⟨ht',hj⟩ := Finset.mem_filter.mp ht
  have hjk : j = k := le_antisymm (hc _ ht').1 hj
  subst j
  have htl : t ≠ l := fun e => hne (Prod.ext rfl e)
  have hkt : k < t := (mem_matchedUnitPairs.mp ht').1
  have hkl : k < l := (mem_matchedUnitPairs.mp hm).1
  have hgap : s k - s l = 1 := (mem_matchedUnitPairs.mp hm).2.2
  have hte : s t = s l := sub_right_inj.mp ((mem_matchedUnitPairs.mp ht').2.2.trans hgap.symm)
  obtain ⟨e,he⟩ := H.reflection
  have hel : s (e l) = s k := by
    rw [he, show s k = 1 + s l from sub_eq_iff_eq_add.mp hgap]
    apply Complex.ext <;> simp
    linarith
  have het : s (e t) = s k := by rw [he,hte,← he l,hel]
  have he_le (i) (hi : s i = s k) : i ≤ k := by
    by_contra! h
    have hi' := hneg i h
    rw [hi] at hi'
    linarith
  have hdup : ∃ i, i < k ∧ s i = s k := by
    rcases (he_le _ hel).lt_or_eq with h|h
    · exact ⟨_,h,hel⟩
    · exact ⟨_,(he_le _ het).lt_of_ne (by rw [← h]; exact e.injective.ne htl),het⟩
  obtain ⟨i,hi,hei⟩ := hdup
  rcases htl.lt_or_gt with h|h
  · exact ⟨i,k,t,l,hi,hkt,h,hei,hte,(mem_matchedUnitPairs.mp ht').2.2,hr⟩
  · exact ⟨i,k,l,t,hi,hkl,h,hei,hte.symm,hgap,hr⟩

theorem successive_of_regular (hb : 3 ≤ b) (hr : IsRegularDatumExponent (sourceLabels S) s) :
    HasSuccessiveUnitPairs (sourceLabels S) s := by
  by_contra hn
  obtain ⟨i,j,_,_,hij,_,_,he,_⟩ := (H.repeated_of_no_successive hb hn).2
  exact hij.ne (hr (Prod.ext (H.common i j) he))

end HasDatumPacketEvaluation
end Langlands.Global.GeneralLinearResidual
