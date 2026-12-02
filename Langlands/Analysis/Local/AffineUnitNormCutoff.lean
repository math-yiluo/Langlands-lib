import Langlands.Analysis.Local.AffineUnitBalls
import Langlands.Analysis.Local.UnitNormCutoff

/-! # Small compact open subgroups preserving the unit norm cutoffs -/

noncomputable section

namespace Langlands.QuotientIntegration

open Metric Set

universe u v

variable {A : Type v} [NormedRing A] [IsUltrametricDist A]

private theorem norm_mul_right_le_of_sub_one (x : A) (u : Aˣ) (hu : ‖(u : A) - 1‖ ≤ 1) :
    ‖x * (u : A)‖ ≤ ‖x‖ := by
  have h : x * (u : A) = x + x * ((u : A) - 1) := by rw [mul_sub, mul_one, add_sub_cancel]
  rw [h]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le le_rfl
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg x) hu))

private theorem norm_mul_left_le_of_sub_one (x : A) (u : Aˣ) (hu : ‖(u : A) - 1‖ ≤ 1) :
    ‖(u : A) * x‖ ≤ ‖x‖ := by
  have h : (u : A) * x = x + ((u : A) - 1) * x := by rw [sub_mul, one_mul, add_sub_cancel]
  rw [h]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le le_rfl
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg x) hu))

theorem unitNormCutoff_mul_right_iff (r : ℝ) (g u : Aˣ)
    (hu : ‖(u : A) - 1‖ ≤ 1) (hv : ‖((u⁻¹ : Aˣ) : A) - 1‖ ≤ 1) :
    g * u ∈ unitNormCutoff r ↔ g ∈ unitNormCutoff r := by
  have hMul (x y : Aˣ) (hy : ‖(y : A) - 1‖ ≤ 1) (hz : ‖((y⁻¹ : Aˣ) : A) - 1‖ ≤ 1) :
      x ∈ unitNormCutoff r → x * y ∈ unitNormCutoff r := by
    intro h
    change max ‖((x * y : Aˣ) : A)‖ ‖(((x * y)⁻¹ : Aˣ) : A)‖ ≤ r
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    exact (max_le_max (norm_mul_right_le_of_sub_one (x : A) y hy)
      (norm_mul_left_le_of_sub_one ((x⁻¹ : Aˣ) : A) y⁻¹ hz)).trans h
  constructor
  · intro h
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hMul (g * u) u⁻¹ hv (by simpa using hu) h
  · exact hMul g u hu hv

/-- Right multiplication by a sufficiently small unit preserves each quotient norm cutoff. -/
theorem unitQuotientNormCutoff_mul_right_iff (H : Subgroup Aˣ) [H.Normal] (r : ℝ)
    (q : Aˣ ⧸ H) (u : Aˣ) (hu : ‖(u : A) - 1‖ ≤ 1) (hv : ‖((u⁻¹ : Aˣ) : A) - 1‖ ≤ 1) :
    q * (u : Aˣ ⧸ H) ∈ QuotientGroup.mk '' unitNormCutoff r ↔
      q ∈ QuotientGroup.mk '' unitNormCutoff r := by
  constructor
  · rintro ⟨g, hg, hq⟩
    refine ⟨g * u⁻¹,
      (unitNormCutoff_mul_right_iff r g u⁻¹ hv (by simpa using hu)).2 hg, ?_⟩
    rw [QuotientGroup.mk_mul, hq, mul_assoc, ← QuotientGroup.mk_mul, mul_inv_cancel,
      QuotientGroup.mk_one, mul_one]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * u, (unitNormCutoff_mul_right_iff r g u hu hv).2 hg, QuotientGroup.mk_mul H g u⟩

variable (F : Type u) [NontriviallyNormedField F] [NormedAlgebra F A]

/-- Any open identity neighborhood contains all sufficiently small affine unit
balls. These balls are compact open subgroups and preserve the unit norm cutoffs. -/
def AffineUnitNormCutoffStatement {A : Type v} [NormedRing A] [IsUltrametricDist A]
    [CompleteSpace A] [ProperSpace A] : Prop :=
  ∀ U : Set Aˣ, IsOpen U → (1 : Aˣ) ∈ U →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ ρ → ∃ K : OpenSubgroup Aˣ, IsCompact (K : Set Aˣ) ∧ (K : Set Aˣ) ⊆ U ∧
        ∀ u : Aˣ, u ∈ K ↔ ‖(u : A) - 1‖ ≤ r

include F in
theorem affineUnitNormCutoff [CompleteSpace A] [ProperSpace A] :
    AffineUnitNormCutoffStatement (A := A) := by
  intro U hU hOne
  obtain ⟨r₀, hr₀, hSubgroup⟩ :=
    Langlands.Analysis.exists_compactOpenSubgroup_affineBall (ContinuousLinearEquiv.refl F A)
  have hVal := Units.isOpenEmbedding_val (R := A)
  have hOpen := hVal.isOpenMap U hU
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hOpen (1 : A) ⟨1, hOne, rfl⟩
  let ρ := min r₀ (min 1 (s / 2))
  have hρ : 0 < ρ := lt_min hr₀ (lt_min zero_lt_one (half_pos hs))
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρs : ρ < s := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs)
  refine ⟨ρ, hρ, hρ₁, fun r hr hrρ => ?_⟩
  obtain ⟨K, hK, hRange⟩ := hSubgroup r hr (hrρ.trans (min_le_left _ _))
  have hEq (u : Aˣ) : u ∈ K ↔ ‖(u : A) - 1‖ ≤ r := by
    have hRange' : Set.range (fun u : K => (u : Aˣ).val - 1) = closedBall (0 : A) r := by
      have hRefl : ⇑(ContinuousLinearEquiv.refl F A) = id := rfl
      rwa [hRefl, image_id] at hRange
    rw [← mem_closedBall_zero_iff, ← hRange']
    constructor
    · exact fun hu => ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨v, hv⟩
      have he : (v : Aˣ) = u := Units.ext (sub_left_inj.mp hv)
      exact he ▸ v.property
  refine ⟨K, hK, fun u hu => ?_, hEq⟩
  have hub : (u : A) ∈ ball (1 : A) s :=
    mem_ball.mpr (by rw [dist_eq_norm]; exact ((hEq u).mp hu).trans_lt (hrρ.trans_lt hρs))
  obtain ⟨v, hv, hEqVal⟩ := hball hub
  exact (hVal.injective hEqVal) ▸ hv

end Langlands.QuotientIntegration
