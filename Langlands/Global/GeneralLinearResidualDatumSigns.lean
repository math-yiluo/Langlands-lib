import Langlands.Global.GeneralLinearResidualDatumMatchedDecay

/-! # Strict signs and positions of matching unit walls -/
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
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- A matching unit wall with both endpoints in the specified set. -/
def HasDatumWallIn (L : Fin b → α) (s : Z) (U : Set (Fin b)) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, i < j ∧ L i = L j ∧ s i - s j = 1

private theorem exists_top_profile {k : Fin b} (h : ¬ HasDatumWallIn L s (Iic k)) :
    ∃ x : Y, IsMatchedGapProfile L s x ∧ (∀ i, x i ≤ x k) ∧ ∀ j, k < j → x j < x k := by
  let t := fun i : Fin b => i.val - k.val
  refine ⟨fun i => -(t i : ℝ), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact neg_le_neg (by exact_mod_cast (show t i ≤ t j by unfold t; omega))
  · intro i j hij he hs
    have hj : k < j := lt_of_not_ge (fun hj => h ⟨i, hij.le.trans hj, j, hj, hij, he, hs⟩)
    have ha : (t i : ℝ) + 1 ≤ t j := by exact_mod_cast (show t i + 1 ≤ t j by unfold t; omega)
    linarith
  · intro i
    exact neg_le_neg (by exact_mod_cast (show t k ≤ t i by unfold t; omega))
  · intro j hj
    exact neg_lt_neg (by exact_mod_cast (show t k < t j by unfold t; omega))

private theorem exists_bottom_profile {k : Fin b} (h : ¬ HasDatumWallIn L s (Ici k)) :
    ∃ x : Y, IsMatchedGapProfile L s x ∧ (∀ i, x k ≤ x i) ∧ ∀ j, j < k → x k < x j := by
  let t := fun i : Fin b => k.val - i.val
  refine ⟨fun i => (t i : ℝ), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    dsimp only; exact_mod_cast (show t j ≤ t i by unfold t; omega)
  · intro i j hij he hs
    have hi : i < k := lt_of_not_ge (fun hi => h ⟨i, hi, j, hi.trans hij.le, hij, he, hs⟩)
    have ha : (t j : ℝ) + 1 ≤ t i := by exact_mod_cast (show t j + 1 ≤ t i by unfold t; omega)
    linarith
  · intro i
    dsimp only; exact_mod_cast (show t k ≤ t i by unfold t; omega)
  · intro j hj
    dsimp only; exact_mod_cast (show t k < t j by unfold t; omega)

private theorem extremal_direction (k : Fin b) (p : ℝ) :
    ∃ y : Y, ∑ i, y i = 0 ∧ ∀ x : Y, heightRaySlope x y = ∑ i, p * (x k - x i) := by
  let y := fun i : Fin b => (if i = k then (b : ℝ) * p else 0) - p
  refine ⟨y, ?_, fun x => ?_⟩
  · simp [y, Finset.sum_sub_distrib]
  · simp only [heightRaySlope, y, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

open DatumGramContour
namespace HasDatumPacketEvaluation
variable (H : HasDatumPacketEvaluation d hd S φ s)
include H

theorem strict_at_extremum {x : Y} (hx : IsMatchedGapProfile (sourceLabels S) s x)
    (k : Fin b) (p : ℝ) (h : ∀ i, 0 ≤ p * (x k - x i)) (hj : ∃ j, 0 < p * (x k - x j)) :
    0 < p * (s k).re := by
  obtain ⟨y, hy, he⟩ := extremal_direction k p
  have ha : 0 < heightRaySlope x y := by
    obtain ⟨j, hj⟩ := hj
    rw [he]
    exact Finset.sum_pos' (fun i _ => h i) ⟨j, Finset.mem_univ _, hj⟩
  have hm (τ : Equiv.Perm (Fin b)) : heightRaySlope (x ∘ τ) y ≤ heightRaySlope x y := by
    rw [he, he, ← Equiv.sum_comp τ (fun i => p * (x k - x i))]
    apply Finset.sum_le_sum
    intro i _
    simp only [Function.comp_apply]
    linarith [h (τ k)]
  have hpos := H.matched_positive hx hy ha hm
  have hz := congrArg Complex.re H.sum_eq_zero
  simp only [Complex.re_sum, Complex.zero_re] at hz
  rw [he] at hpos
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpos
  rw [mul_left_comm] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

theorem pos_of_no_prefix_wall (k j : Fin b) (hkj : k < j)
    (h : ¬ HasDatumWallIn (sourceLabels S) s (Iic k)) : 0 < (s k).re := by
  obtain ⟨x, hx, hle, hlt⟩ := exists_top_profile h
  simpa using H.strict_at_extremum hx k 1 (fun i => by simpa using hle i)
    ⟨j, by simpa using hlt j hkj⟩

theorem neg_of_no_suffix_wall (k j : Fin b) (hjk : j < k)
    (h : ¬ HasDatumWallIn (sourceLabels S) s (Ici k)) : (s k).re < 0 := by
  obtain ⟨x, hx, hle, hlt⟩ := exists_bottom_profile h
  simpa using H.strict_at_extremum hx k (-1) (fun i => by linarith [hle i])
    ⟨j, by linarith [hlt j hjk]⟩

theorem wall_dichotomy (i k j : Fin b) (hi : i < k) (hj : k < j) :
    HasDatumWallIn (sourceLabels S) s (Iic k) ∨ HasDatumWallIn (sourceLabels S) s (Ici k) :=
  or_iff_not_imp_left.mpr fun h => by
    by_contra hn
    exact (H.neg_of_no_suffix_wall k i hi hn).not_ge (H.pos_of_no_prefix_wall k j hj h).le

end HasDatumPacketEvaluation
end Langlands.Global.GeneralLinearResidual
