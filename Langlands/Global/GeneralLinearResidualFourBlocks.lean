import Langlands.Global.GeneralLinearResidualDatumSuccessivePairs

/-! # Restrictions on the four-block packet exponents -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
open scoped ComplexConjugate

/-- The two possible configurations in four blocks after excluding Speh shape. -/
def HasFourBlockPattern (s : Fin 4 → ℂ) : Prop :=
  s = ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)] ∨
  ∃ r : ℝ, 1 / 2 < r ∧ r ≤ 1 ∧ s = ![(r : ℂ), (r : ℂ) - 1, 1 - (r : ℂ), -(r : ℂ)]

variable {s : Fin 4 → ℂ}

private theorem index_order_four {i j k l : Fin 4} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by omega

private theorem four_sum (hz : ∑ i, s i = 0) : s 0 + s 1 + s 2 + s 3 = 0 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hz

theorem HasRepeatedHalfStep.four (h : HasRepeatedHalfStep s) (hz : ∑ i, s i = 0) :
    s = ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)] := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,ha,hb,hc,_⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := index_order_four hij hjk hkl
  have ht := four_sum hz
  have h1 : s 1 = 1 / 2 := by linear_combination (ht - ha + 2 * hc + hb) / 4
  have h2 : s 2 = -(1 / 2) := by linear_combination h1 - hc
  funext i
  fin_cases i
  · exact ha.trans h1
  · exact h1
  · exact h2
  · exact hb.symm.trans h2

private theorem pattern_of_disjoint (hz : ∑ i, s i = 0) (hr : HasHeightReflection s)
    (ha : s 0 - s 1 = 1) (hb : s 2 - s 3 = 1) (hp : (s 2).re < 1 / 2)
    (hu : (s 0).re ≤ 1) : HasFourBlockPattern s := by
  have ht := four_sum hz
  have h3 : s 3 = -s 0 := by linear_combination (ht + ha - hb) / 2
  have h1 : s 1 = s 0 - 1 := by linear_combination -ha
  have h2 : s 2 = 1 - s 0 := by linear_combination hb + h3
  rw [h2, Complex.sub_re, Complex.one_re] at hp
  have hlo : 1 / 2 < (s 0).re := by linarith
  obtain ⟨e,he⟩ := hr
  have he0 : e 0 = 3 := by
    have hn : (s (e 0)).re = -(s 0).re := by rw [he]; simp
    generalize e 0 = i at hn ⊢
    fin_cases i <;> simp [h1,h2] at hn ⊢ <;> linarith
  have hreal : s 0 = ((s 0).re : ℂ) := by
    have hx := he 0
    rw [he0,h3] at hx
    have him := congrArg Complex.im hx
    simp only [Complex.neg_im, Complex.conj_im] at him
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    linarith
  right
  refine ⟨(s 0).re,hlo,hu,?_⟩
  rw [← hreal]
  funext i
  fin_cases i
  · rfl
  · exact h1
  · exact h2
  · exact h3

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin 4 → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

namespace HasDatumPacketEvaluation
variable (H : HasDatumPacketEvaluation d hd S φ s)
    (hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s))
include H hn

private theorem chain_four {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (ha : s i - s j = 1) (hb : s j - s k = 1)
    (hu : ∀ l, |(s l).re| ≤ 1) : s 0 - s 1 = 1 ∧ s 2 - s 3 = 1 := by
  have ha' : (s i).re - (s j).re = 1 := congrArg Complex.re ha
  have hb' : (s j).re - (s k).re = 1 := congrArg Complex.re hb
  have hi : (s i).re = 1 := by linarith [(abs_le.mp (hu i)).2,(abs_le.mp (hu k)).1]
  have hj : (s j).re = 0 := by linarith
  have hk : (s k).re = -1 := by linarith
  have hsum : (s 0).re + (s 1).re + (s 2).re + (s 3).re = 0 :=
    congrArg Complex.re (four_sum H.sum_eq_zero)
  have h0 : i = 0 := by
    by_contra h
    obtain ⟨_,rfl,rfl,rfl⟩ := index_order_four (show (0 : Fin 4) < i by omega) hij hjk
    have hpos := H.pos_of_no_prefix_wall 0 1 (by decide) (by
      rintro ⟨m,_,l,hl,hml,_⟩; change l ≤ 0 at hl; omega)
    linarith
  have h3 : k = 3 := by
    by_contra h
    obtain ⟨_,rfl,rfl,_⟩ := index_order_four hij hjk (show k < (3 : Fin 4) by omega)
    have hneg := H.neg_of_no_suffix_wall 3 2 (by decide) (by
      rintro ⟨m,hm,l,_,hml,_⟩; change 3 ≤ m at hm; omega)
    rw [h0] at hi
    linarith
  subst i k
  have hm : (s 1).re = 0 ∧ (s 2).re = 0 := by
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> constructor <;> linarith
  have heq : s 1 = s 2 := by
    by_contra h
    apply hn
    apply H.speh_of_ordered_regular (by decide)
    · intro m n hmn
      fin_cases m <;> fin_cases n <;> simp [hi,hk,hm.1,hm.2] at hmn ⊢
    · intro m n hmn
      have he : s m = s n := (Prod.mk.inj hmn).2
      have he' := congrArg Complex.re he
      fin_cases m <;> fin_cases n <;> simp [hi,hk,hm.1,hm.2] at he' he ⊢
      all_goals first | exact h he | exact h he.symm | norm_num at he'
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · exact ⟨ha, by rw [← heq]; exact hb⟩
  · exact ⟨by rw [heq]; exact ha, hb⟩

/-- Aside from the full interval, the four exponents have one of two
explicit real forms. The two inner entries can occur in increasing order. -/
theorem four_pattern : HasFourBlockPattern s := by
  by_cases hp : HasSuccessiveUnitPairs (sourceLabels S) s
  case neg => exact Or.inl ((H.repeated_of_no_successive (by decide) hp).2.four H.sum_eq_zero)
  have hu (i) : |(s i).re| ≤ 1 := by
    by_contra! h
    exact hn (H.speh_of_large (by decide) i (by norm_num; linarith))
  suffices h : s 0 - s 1 = 1 ∧ s 2 - s 3 = 1 from
    pattern_of_disjoint H.sum_eq_zero H.reflection h.1 h.2
      (H.penultimate_bound (by decide) 2 (by decide)) (abs_le.mp (hu 0)).2
  obtain ⟨⟨i,j⟩,hp,⟨k,l⟩,hq,hjk⟩ := hp
  obtain ⟨hij,_,ha⟩ : i < j ∧ _ ∧ s i - s j = 1 := mem_matchedUnitPairs.mp hp
  obtain ⟨hkl,_,hb⟩ : k < l ∧ _ ∧ s k - s l = 1 := mem_matchedUnitPairs.mp hq
  change j ≤ k at hjk
  rcases hjk.eq_or_lt with rfl|hjk
  · exact H.chain_four hn hij hkl ha hb hu
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := index_order_four hij hjk hkl
    exact ⟨ha,hb⟩

end HasDatumPacketEvaluation
end Langlands.Global.GeneralLinearResidual
