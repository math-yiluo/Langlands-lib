import Langlands.Global.GeneralLinearResidualThreeBlocks

/-! # The remaining packet evaluations for residual cuspidal data -/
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
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}

/-- Dropping a step between two adjacent unequal labels gives an ordered
profile of width at most `b - 2`. -/
theorem exists_shorter_profile {α : Type*} {L : Fin b → α} {u v : Fin b}
    (huv : u.val + 1 = v.val) (h : L u ≠ L v) :
    ∃ x : Fin b → ℝ, IsOrderedGapProfile L x ∧ ∀ i j, x i - x j ≤ (b : ℝ) - 2 := by
  let t (i : Fin b) := if i.val ≤ u.val then i.val else i.val - 1
  have hle (i j : Fin b) (hij : i ≤ j) : t i ≤ t j := by unfold t; split_ifs <;> omega
  have hlt (i j : Fin b) (hij : i < j) (he : L i = L j) : t i + 1 ≤ t j := by
    by_contra hn
    have h' : i = u ∧ j = v := by unfold t at hn; split_ifs at hn <;> omega
    exact h (h'.1 ▸ h'.2 ▸ he)
  refine ⟨fun i => -(t i : ℝ), ⟨fun i j hij => neg_le_neg (by exact_mod_cast hle i j hij), ?_⟩, ?_⟩
  · intro i j hij he
    have ht : (t i : ℝ) + 1 ≤ t j := by exact_mod_cast hlt i j hij he
    linarith
  · intro i j
    have ht : t j + 2 ≤ b := by unfold t; split <;> omega
    have ht' : (t j : ℝ) + 2 ≤ b := by exact_mod_cast ht
    linarith [Nat.cast_nonneg (α := ℝ) (t i)]

theorem HasDatumPacketEvaluation.common_of_large (H : HasDatumPacketEvaluation d hd S φ s)
    (k : Fin b) (hk : (b : ℝ) - 2 < 2 * |(s k).re|) : HasCommonDatumClass F S := by
  have hadj (u v : Fin b) (huv : u.val + 1 = v.val) : sourceLabels S u = sourceLabels S v := by
    by_contra hn
    obtain ⟨x, hx, h⟩ := exists_shorter_profile huv hn
    have hl := H.ordered_bound hx k 1 (b - 2 : ℝ) (fun i => by simpa using h k i)
    have hr := H.ordered_bound hx k (-1) (b - 2 : ℝ) (fun i => by linarith [h i k])
    rcases le_total 0 (s k).re with ha | ha
    · rw [abs_of_nonneg ha] at hk
      linarith
    · rw [abs_of_nonpos ha] at hk
      linarith
  let z : Fin b := ⟨0, Nat.zero_le k.val |>.trans_lt k.isLt⟩
  have he (i : Fin b) : sourceLabels S z = sourceLabels S i := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hadj _ _ rfl)
  exact fun i j => (he i).symm.trans (he j)

theorem HasDatumPacketEvaluation.speh_of_interval (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (e : Equiv.Perm (Fin b)) (he : s = fun i => (intervalExponent b (e i) : ℂ)) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  let z : Fin b := ⟨0, by omega⟩
  have hc : HasCommonDatumClass F S := by
    apply H.common_of_large (e.symm z)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2))
    simp only [he, Equiv.apply_symm_apply, Complex.ofReal_re, intervalExponent, z, Nat.cast_zero]
    linarith
  rw [he]
  exact hc.speh F hb H.choose e

/-- Necessary restrictions on the exponents of any remaining non-Speh
evaluation. The label condition is imposed on the source of the inversion. -/
def HasHigherMatchingSupport {α : Type*} (L : Fin b → α) (s : Fin b → ℂ) : Prop :=
  4 ≤ b ∧ (∑ i, s i) = 0 ∧
  (∀ e : Equiv.Perm (Fin b), s ≠ fun i => (intervalExponent b (e i) : ℂ)) ∧
  (∀ x : Fin b → ℝ, IsOrderedGapProfile L x → ∀ (k : Fin b) (p r : ℝ),
    (∀ i, p * (x k - x i) ≤ r) → 2 * p * (s k).re ≤ r) ∧
  (∀ (k : Fin b) (p r : ℝ), 0 ≤ r → HasMatchingGapBound L s k p r → 2 * p * (s k).re ≤ r) ∧
  ∃ (w : Equiv.Perm (Fin b)) (j h : Fin b), MatchesDatumWall L s w j h ∧
    ¬ AllowsPairShift L w j h ∧ ¬ ((∀ i, j ≤ i) ∧ ∀ i, i ≤ h)

theorem HasDatumPacketEvaluation.higherMatchingSupport (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 3 ≤ b) (hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s)) :
    HasHigherMatchingSupport (sourceLabels S) s := by
  have hb' : 1 < b := by omega
  have h4 : 4 ≤ b := by
    by_contra h
    have h3 : b = 3 := by omega
    subst b
    exact hn H.speh_three
  obtain ⟨w, _, j, h, hm⟩ := H.matching_obstruction hb' hn
  exact ⟨h4, H.sum_eq_zero, fun e he => hn (H.speh_of_interval hb' e he),
    fun _ hx => H.ordered_bound hx, fun _ _ _ => H.matching_bound hb', w, j, h, hm⟩

variable {k : ℕ} {n : Fin k → ℕ} {V : ∀ i, CuspidalOperatorRealization F (n i)}
theorem speh_of_class_equiv (e : Fin k ≃ Fin b) (he : ∀ i,
    (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) = ⟨d (e i), (S (e i)).isoClass⟩)
    (hs : HasResidualSpehShape F d S) : HasResidualSpehShape F n V := by
  obtain ⟨m, t, A, hm, hA, hclasses⟩ := hs
  refine ⟨m, t, A, hm, hA, Eq.trans ?_ hclasses⟩
  let c (i : Fin b) : PositiveRankCuspidalClass F := ⟨d i, (S i).isoClass⟩
  have he' : (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) = c ∘ e := funext he
  rw [he', ← Multiset.map_map, Multiset.map_univ_val_equiv]

local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))}
    {U : IrreducibleOperatorSubquotient F a} {hn : ∑ i, (n i + 1) = a + 1}

/-- The residual Speh assertion for at most three inducing blocks. -/
theorem residual_speh_of_le_three {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hk : k ≤ 3) : HasResidualSpehShape F n V := by
  rcases speh_or_equalRankPacketSupport hj hW hres R hR hU with hs | hp
  · exact hs
  obtain ⟨b, d, hd, S, Q, φ, s, hb, _, _, _, hE, e, he⟩ := hp
  have hkb : k = b := by simpa using Fintype.card_congr e
  have hb3 : b = 3 := by omega
  clear hkb
  subst b
  exact speh_of_class_equiv e he hE.speh_three

theorem residualSpehDatum_of_higherMatchingSupport
    (h : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
      (a b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization K (d i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
      (φ : AdelicGL K (a + 1) → ℂ) (s : Fin b → ℂ),
      (∀ i j, d i = d j) → (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      HasDatumPacketEvaluation d hd S φ s → HasHigherMatchingSupport (sourceLabels S) s →
      HasResidualSpehShape K d (datumNormTwists K S s)) : GeneralLinearResidualSpehDatumStatement := by
  apply residualSpehDatum_of_equalRankEvaluations
  intro K _ _ _ r b d hd S Q φ s hb heq _ hQ hE
  by_contra hn
  exact hn (h K r b d hd S Q φ s heq hQ hE (hE.higherMatchingSupport hb hn))

end Langlands.Global.GeneralLinearResidual
