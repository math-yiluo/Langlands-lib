import Langlands.Global.GeneralLinearResidualDatumOrderedGrowth

/-! # Speh shape for residual data with at most three inducing blocks -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped InnerProductSpace Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.GeneralLinear Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

/-- At least two distinct ordered pairs in a triple have unit gap. -/
def HasTwoTripleGaps (s : Fin 3 → ℂ) : Prop :=
  (s 0 - s 1 = 1 ∧ s 0 - s 2 = 1) ∨ (s 0 - s 1 = 1 ∧ s 1 - s 2 = 1) ∨
    (s 0 - s 2 = 1 ∧ s 1 - s 2 = 1)

private theorem shift_of_swap_three {α : Type*} {L : Fin 3 → α} {w : Equiv.Perm (Fin 3)}
    {j h : Fin 3} (hlt : j < h) (hw : w h = j ∧ w j = h) : AllowsPairShift L w j h := by
  have hi (p : Fin 3 × Fin 3) (hp : p ∈ permutationInversions 3 w) :
      (p.2 ≠ j ∧ p.1 ≠ h) ∧ j ≤ p.1 ∧ (p.1 = j → p.2 ≤ h) := by
    obtain ⟨ha, hb⟩ := (mem_permutationInversions_iff 3 w p).mp hp
    have h₁ : w p.1 = w j ↔ p.1 = j := w.injective.eq_iff
    have h₂ : w p.1 = w h ↔ p.1 = h := w.injective.eq_iff
    have h₃ : w p.2 = w j ↔ p.2 = j := w.injective.eq_iff
    have h₄ : w p.2 = w h ↔ p.2 = h := w.injective.eq_iff
    omega
  exact ⟨fun p hp => (hi p hp).1, fun p hp => (hi p (Finset.mem_inter.mp hp).2).2⟩

private theorem ordered_pair_three {i j : Fin 3} (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega

theorem MatchesDatumWall.twoTripleGaps {α : Type*} {L : Fin 3 → α} {s : Fin 3 → ℂ}
    {w : Equiv.Perm (Fin 3)} {j h : Fin 3} (H : MatchesDatumWall L s w j h)
    (hn : ¬ AllowsPairShift L w j h) : HasTwoTripleGaps s := by
  obtain ⟨hlt, _, hs, hw, ht⟩ := H
  by_contra hg
  apply hn
  apply shift_of_swap_three hlt
  have h₁ := ordered_pair_three hlt
  have h₂ := ordered_pair_three hw
  unfold HasTwoTripleGaps at hg
  grind

private theorem triple_ordered_profile {α : Type*} {L : Fin 3 → α} (hn : ¬ ∀ i j, L i = L j) :
    ∃ x : Fin 3 → ℝ, IsOrderedGapProfile L x ∧ ∀ i, 1 * (x 0 - x i) ≤ 1 := by
  by_cases h : L 0 = L 1
  · have h' : L 1 ≠ L 2 := by
      intro he
      exact hn (by intro i j; fin_cases i <;> fin_cases j <;> simp_all)
    refine ⟨![1, 0, 0], ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at *
    · intro i j hij he
      rcases ordered_pair_three hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num
      · norm_num
      · exact (h' he).elim
    · intro i; fin_cases i <;> norm_num
  · refine ⟨![1, 1, 0], ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at *
    · intro i j hij he
      rcases ordered_pair_three hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h he).elim
      · norm_num
      · norm_num
    · intro i; fin_cases i <;> norm_num

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
    {d : Fin 3 → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ} {s : Fin 3 → ℂ}

theorem HasDatumPacketEvaluation.triple_chain (H : HasDatumPacketEvaluation d hd S φ s)
    (hg : HasTwoTripleGaps s) : s 0 - s 1 = 1 ∧ s 1 - s 2 = 1 := by
  have hz := H.sum_eq_zero
  rw [Fin.sum_univ_three] at hz
  have hz' := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.zero_re] at hz'
  rcases hg with ⟨h₁,h₂⟩ | h | ⟨h₁,h₂⟩
  · have ha := congrArg Complex.re h₁
    have hb := congrArg Complex.re h₂
    simp only [Complex.sub_re, Complex.one_re] at ha hb
    have hf : (s 0).re ≤ 1 / 2 := by
      apply H.common_first_bound (by decide)
      intro i j hij he
      rcases ordered_pair_three hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rfl
      · have hc := congrArg Complex.re he
        simp only [Complex.sub_re, Complex.one_re] at hc
        linarith
    linarith
  · exact h
  · have ha := congrArg Complex.re h₁
    have hb := congrArg Complex.re h₂
    simp only [Complex.sub_re, Complex.one_re] at ha hb
    have hf : -(1 / 2) ≤ (s 2).re := by
      apply H.common_last_bound (by decide)
      intro i j hij he
      rcases ordered_pair_three hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hc := congrArg Complex.re he
        simp only [Complex.sub_re, Complex.one_re] at hc
        linarith
      · rfl
      · rfl
    linarith

theorem HasDatumPacketEvaluation.speh_three (H : HasDatumPacketEvaluation d hd S φ s) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  by_contra hn
  obtain ⟨w, _, j, l, hm, ho, _⟩ := H.matching_obstruction (by decide) hn
  obtain ⟨h₁, h₂⟩ := H.triple_chain (hm.twoTripleGaps ho)
  have hz := H.sum_eq_zero
  rw [Fin.sum_univ_three] at hz
  have h0 : s 0 = 1 := by linear_combination (hz + 2 * h₁ + h₂) / 3
  have h1 : s 1 = 0 := by linear_combination h0 - h₁
  have h2 : s 2 = -1 := by linear_combination h1 - h₂
  have hc : HasCommonDatumClass F S := by
    change ∀ i j, sourceLabels S i = sourceLabels S j
    by_contra h
    obtain ⟨x, hx, he⟩ := triple_ordered_profile h
    have hh := H.ordered_bound hx 0 1 1 he
    norm_num [h0] at hh
  apply hn
  have he : s = fun i => (intervalExponent 3 ((Equiv.refl (Fin 3)) i) : ℂ) := by
    funext i
    fin_cases i <;> norm_num [intervalExponent, h0, h1, h2]
  rw [he]
  exact hc.speh F (by decide) H.choose _
