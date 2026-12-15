import Langlands.Covering.KazhdanPatterson.KPDiscreteLineMomentStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoHeckeDistance

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global CompletionPadic
open Langlands.Automorphic Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open RankTwoMoments

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local instance (r : ℕ) : IsInvInvariant (sphericalHaar F r) := sphericalHaar_isInvInvariant F r
local instance (r : ℕ) : IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

variable {I J W : Type} {z : I ⊕ J → W → Pair} {y : W → Pair} {R : W → ℝ}

private theorem eval_control
    (hz : ∀ k w, Hermitian (z k w) ∧ ‖RankTwoMoments.trace (z k w)‖ ≤ R w)
    (hi : ∀ i w, RankTwoMoments.trace (z (.inl i) w) = RankTwoMoments.trace (y w) ∧
      det (z (.inl i) w) = det (y w)) (w : W) (f : SphericalHeckeAlgebra F 1) :
    (∃ B : ℝ, ∀ k, ‖eval F (z k w) f‖ ≤ B) ∧
    ∀ i, eval F (z (.inl i) w) f = eval F (y w) f := by
  classical
  let P (u : (W → Pair) → ℂ) := (∃ B : ℝ, ∀ k, ‖u (z k)‖ ≤ B) ∧ ∀ i, u (z (.inl i)) = u y
  have hadd (a b) (ha : P a) (hb : P b) : P (fun z => a z + b z) := by
    obtain ⟨⟨A,hA⟩,ha⟩ := ha
    obtain ⟨⟨B,hB⟩,hb⟩ := hb
    exact ⟨⟨A+B, fun k => (norm_add_le _ _).trans (add_le_add (hA k) (hB k))⟩,
      fun i => congrArg₂ (· + ·) (ha i) (hb i)⟩
  have hscale (c : ℂ) (a) (ha : P a) : P (fun z => c * a z) := by
    obtain ⟨⟨A,hA⟩,ha⟩ := ha
    exact ⟨⟨‖c‖*A, fun k => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hA k) (norm_nonneg _))⟩,
      fun i => congrArg (c * ·) (ha i)⟩
  have hw (l : List (W × ℕ × ℤ)) : P (word l) := by
    induction l with
    | nil => exact ⟨⟨1, by simp [word]⟩, fun i => rfl⟩
    | cons a l ih =>
      obtain ⟨v,m,n⟩ := a
      obtain ⟨⟨B,hB⟩,he⟩ := ih
      refine ⟨⟨|R v| ^ m * B, fun k => ?_⟩, fun i => ?_⟩
      · change ‖RankTwoMoments.trace (z k v) ^ m * det (z k v) ^ n * word l (z k)‖ ≤ _
        rw [norm_mul, norm_mul, norm_zpow, (hz k v).1.1, one_zpow, mul_one, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hz k v).2.trans (le_abs_self _)) m)
          (hB k) (norm_nonneg _) (by positivity)
      · simp only [word, List.map_cons, List.prod_cons, (hi i v).1, (hi i v).2]
        exact congrArg (_ * ·) (he i)
  simpa only [Finset.prod_singleton, P] using
    spherical_tests P hadd hscale (fun _ => F) hw {w} (fun _ => f)

set_option maxHeartbeats 1500000 in
private theorem inserted_zero {c : I ⊕ J → ℂ}
    (hz : ∀ k w, Hermitian (z k w) ∧ ‖RankTwoMoments.trace (z k w)‖ ≤ R w)
    (hy : ∀ w, Hermitian (y w)) (h : LineMoments z y c 0) (w : W)
    (T : Finset W) (f : W → SphericalHeckeAlgebra F 1) :
    HasSum (fun k => c k * ∏ v ∈ T, eval F (z k v) (f v)) 0 := by
  obtain ⟨hs, -, L, ρ, d, hρ, hline, hr, hd, hsum, hdiff⟩ :=
    h.insertions hz (fun _ => F) w T f
  have hb (k) := le_radius F (R w) (y w) (z k w) (hz k w).1
    ((hz k w).2.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num))))
  have hh := kpHeckeDistance_bound (radius_pos (R w) (y w)) (U F) (D F)
    (fun k => eval F (z k w)) (eval F (y w)) ρ
    (fun k => ⟨eval_star _ (hz k w).1 _, eval_star _ (hz k w).1 _⟩)
    ⟨eval_star _ (hy w) _, eval_star _ (hy w) _⟩ hρ hline hr _ _ d hs hd hsum hdiff
  have H := hh.hasSum (fun k => kpHeckeDistance_mem (radius_pos _ _) (hb k)) ⟨le_rfl, zero_le_one⟩
  simpa only [mul_zero, mul_comm (c _)] using H

set_option maxHeartbeats 1200000 in
/-- The continuous part cancels after every finite tensor of spherical tests. -/
theorem kpDiscreteLineMoment : KPDiscreteLineMomentStatement := by
  classical
  intro W I J w₀ z y R hz hy hi hj a b t ht he
  have hm : LineMoments z y (Sum.elim a b) 0 := by
    obtain ⟨L, v, d, hv, hd, hs, h⟩ := ht
    refine ⟨?_, L, v, d, hv, hd, hs, fun l => ?_⟩
    · simpa only [word, List.map_nil, List.prod_nil, one_mul] using (he []).summable
    · rw [(he l).tsum_eq, (h l).tsum_eq, mul_zero, sub_zero]
  have : Infinite (Global.FinitePlace ℚ) := numberField_finitePlaces_infinite ℚ
  let F := padicField (Classical.arbitrary (Global.FinitePlace ℚ))
  have heq (i w) : eval F (z (.inl i) w) = eval F (y w) :=
    AlgHom.ext fun f => (eval_control F hz hi w f).2 i
  refine ⟨J, fun _ => SphericalHeckeAlgebra F 1, fun _ => inferInstance, fun _ => inferInstance,
    fun k w => eval F (z k w), b, fun i i' w => (heq i w).trans (heq i' w).symm, ?_,
    fun w f => (eval_control F hz hi w f).1, fun w f => ⟨star f, fun k => eval_star F (hz k w).1 f⟩,
    inserted_zero F hz hy hm w₀⟩
  intro j i
  obtain ⟨w, hw⟩ := hj j
  refine ⟨w, fun h => hw ?_⟩
  have h' := h.trans (heq i w)
  exact ⟨by simpa only [eval_U] using DFunLike.congr_fun h' (U F),
    by simpa only [eval_D] using DFunLike.congr_fun h' (D F)⟩

end Langlands.KazhdanPatterson
