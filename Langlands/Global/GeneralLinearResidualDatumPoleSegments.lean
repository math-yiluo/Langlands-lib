import Langlands.Global.GeneralLinearResidualDatumWallMultiplier
import Langlands.Global.GeneralLinearResidualConcentrationScaling

/-! # Segments with explicit pole factors on the near plane -/
noncomputable section
open Set MeasureTheory NumberField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} {L : Fin b → α}
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

private theorem pole_segment_bounds {r : Fin b → ℝ} (hs : Antitone r)
    {u y : Fin b → ℝ} (hy : Antitone y) (hyl : ∀ p ∈ dominantPairs L, 2 ≤ y p.1 - y p.2)
    {J : Finset P} (hj : ∀ p ∈ dominantPairs L \ J, 1 ≤ r p.1 - r p.2)
    {T : ℝ} (ht : 1 ≤ T) (hu : ∀ i, u i = (1 + T⁻¹) * r i) {z : Z}
    (hz : (fun i => (z i).re) ∈ segment ℝ u y) :
    Antitone (fun i => (z i).re) ∧ (∀ i, |(z i).re| ≤ 2 * ‖r‖ + ‖y‖) ∧
      ∀ p ∈ dominantPairs L \ J, T⁻¹ ≤ ‖z p.1 - z p.2 - 1‖ := by
  obtain ⟨a, c, ha, hc, he, hh⟩ := hz
  have ht' : 0 < T := one_pos.trans_le ht
  have ht'' := inv_le_one_of_one_le₀ ht
  have hr (i) : (z i).re = a * u i + c * y i := congrFun hh.symm i
  have hua : Antitone u := by
    intro i j hij
    rw [hu, hu]
    exact mul_le_mul_of_nonneg_left (hs hij) (by positivity)
  refine ⟨fun i j hij => ?_, fun i => ?_, fun p hp => ?_⟩
  · dsimp only
    rw [hr, hr]
    exact add_le_add (mul_le_mul_of_nonneg_left (hua hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hc)
  · rw [hr]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha]
      apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith : a ≤ 1)).trans
      rw [hu, abs_mul, abs_of_pos (by positivity : 0 < 1 + T⁻¹)]
      exact mul_le_mul (by linarith) (norm_le_pi_norm r i)
        (abs_nonneg _) (by norm_num)
    · rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm y i)
  · have hl : 1 + T⁻¹ ≤ u p.1 - u p.2 := by
      rw [hu, hu, ← mul_sub]
      exact le_mul_of_one_le_right (by positivity) (hj p hp)
    have hy' : 1 + T⁻¹ ≤ y p.1 - y p.2 := by linarith [hyl p (Finset.mem_sdiff.mp hp).1]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
    linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hy' hc, congrArg (· * (1 + T⁻¹)) he]

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}
    {D : HeightIntervalChart b} {x : ℝ → D.Centre} {y : D.Centre}

/-- Regularity up to the far plane with a uniform estimate after accounting
for the indicated denominators on the near planes. -/
def HasPoleSegments (C : DatumGramContour F a d hd) (G : Fin C.l → Z → ℂ)
    {D : HeightIntervalChart b} (x : ℝ → D.Centre) (y : D.Centre) (I : Finset P) : Prop :=
  (∀ T : ℝ, 1 ≤ T → C.HasRegularPlaneSegment G (x T) y) ∧
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ i v,
      let z := D.planeParameter (x T) v
      ‖G i z‖ ≤ A * (1 + ‖z‖) ^ N * ‖coordinateDifferenceProduct I 1 z‖⁻¹

theorem HasDominantBounds.pole_segments (H : C.HasDominantBounds g L)
    {r : Fin b → ℝ} (hs : Antitone r)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots (x T) i = (1 + T⁻¹) * r i)
    (hy : Antitone (D.realSlots y)) (hyl : ∀ p ∈ dominantPairs L, 2 ≤ D.realSlots y p.1 - D.realSlots y p.2)
    {J : Finset P} (hJ : J ⊆ dominantPairs L) (hj : ∀ p ∈ dominantPairs L \ J, 1 ≤ r p.1 - r p.2)
    (t : P → ℝ) : ∃ G, C.HasPoleSegments G x y (dominantPairs L \ J) ∧
      ∀ i v, G i (D.planeParameter y v) =
        wallMultiplier J t (D.planeParameter y v) * g i (D.planeParameter y v) := by
  let R := 2 * ‖r‖ + ‖D.realSlots y‖
  obtain ⟨U, F₀, ho, hU, hdF, hB⟩ := H
  obtain ⟨A, N, ha, hb⟩ := hB R
  obtain ⟨Q, M, hdQ, hm, hQ, he⟩ := wallMultiplier_factor J t R
  let I := dominantPairs L \ J
  let P₀ := coordinateDifferenceProduct I 1
  let V := U ∩ {z | P₀ z ≠ 0}
  let G := fun i z => Q z * (F₀ i z / P₀ z)
  have hP : Differentiable ℂ P₀ := by unfold P₀ coordinateDifferenceProduct; fun_prop
  have hseg (T : ℝ) (ht : 1 ≤ T) (z : Z)
      (hz : (fun i => (z i).re) ∈ segment ℝ (D.realSlots (x T)) (D.realSlots y)) :
      z ∈ V ∧ ∀ i, ‖G i z‖ ≤ M * A * T ^ I.card * (1 + ‖z‖) ^ N := by
    obtain ⟨hz₁, hz₂, hz₃⟩ := pole_segment_bounds hs hy hyl hj ht (hx T ht) hz
    have ht' : 0 < T := one_pos.trans_le ht
    have hden : T⁻¹ ^ I.card ≤ ‖P₀ z‖ := by
      rw [← Finset.prod_const]
      unfold P₀ coordinateDifferenceProduct
      rw [Complex.norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hz₃
    refine ⟨⟨hU z hz₁, norm_pos_iff.mp ((by positivity : 0 < T⁻¹ ^ I.card).trans_le hden)⟩, fun i => ?_⟩
    unfold G
    rw [norm_mul, norm_div]
    refine (mul_le_mul (hQ z hz₂) (div_le_div₀ (by positivity : 0 ≤ A * (1 + ‖z‖) ^ N) (hb z hz₁ hz₂ i)
      (by positivity) hden) (by positivity) hm).trans ?_
    rw [inv_pow, div_inv_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨G, ⟨fun T ht => ?_, M * A, N, by positivity, fun T ht i v => ?_⟩, fun i v => ?_⟩
  · have ht' : 0 < T := one_pos.trans_le ht
    refine ⟨V, M * A * T ^ I.card, N, ho.inter (isOpen_ne_fun hP.continuous continuous_const),
      by positivity, fun i => ?_, hseg T ht⟩
    have hf : DifferentiableOn ℂ (F₀ i / P₀) V := by
      rw [div_eq_mul_inv]
      exact ((hdF i).1.mono inter_subset_left).mul (hP.differentiableOn.inv (fun _ hz => hz.2))
    exact hdQ.differentiableOn.mul hf
  · let z := D.planeParameter (x T) v
    have hz : (fun i => (z i).re) ∈ segment ℝ (D.realSlots (x T)) (D.realSlots y) := by
      rw [funext (D.planeParameter_re_realSlots (x T) v)]
      exact left_mem_segment ℝ _ _
    obtain ⟨hz₁, hz₂, _⟩ := pole_segment_bounds hs hy hyl hj ht (hx T ht) hz
    change ‖Q z * (F₀ i z / P₀ z)‖ ≤ M * A * (1 + ‖z‖) ^ N * ‖P₀ z‖⁻¹
    rw [norm_mul, norm_div, div_eq_mul_inv, ← mul_assoc, mul_assoc M A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hQ z hz₂) (hb z hz₁ hz₂ i)
      (norm_nonneg _) hm) (by positivity)
  · let z := D.planeParameter y v
    have hn : coordinateDifferenceProduct (dominantPairs L) 1 z ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr fun hg => ?_
      have hh := congrArg Complex.re hg
      simp only [z, Complex.sub_re, Complex.one_re, D.planeParameter_re_realSlots] at hh
      linarith [hyl p hp]
    have hz : z ∈ V := (hseg 1 le_rfl z (by
      rw [funext (D.planeParameter_re_realSlots y v)]
      exact right_mem_segment ℝ _ _)).1
    have hne : P₀ z ≠ 0 := hz.2
    have hp : coordinateDifferenceProduct (dominantPairs L) 1 z =
        P₀ z * coordinateDifferenceProduct J 1 z := (Finset.prod_sdiff hJ).symm
    change Q z * (F₀ i z / P₀ z) = wallMultiplier J t z * g i z
    rw [(hdF i).2 z hz.1 hn, hp, mul_assoc (P₀ z), mul_div_cancel_left₀ _ hne, he]
    ring

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
