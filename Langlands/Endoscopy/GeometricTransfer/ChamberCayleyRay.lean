import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyReference
import Langlands.Representation.RealReductive.CayleySignedDenominatorProof

/-! # A regular ray through the split segments of a Cayley wall -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.RealReductive.Jump

private theorem linear_lower {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d 0)
    (hd : f 0 = 0 → d ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ε * t ≤ ‖f t‖ := by
  by_cases h : f 0 = 0
  · have hp := norm_pos_iff.mpr (hd h)
    refine ⟨‖d‖ / 2, half_pos hp, ?_⟩
    filter_upwards [hf.tendsto_slope_zero_right.norm.eventually (lt_mem_nhds (half_lt_self hp)),
      self_mem_nhdsWithin] with t ht ht0
    change 0 < t at ht0
    simp only [zero_add, h, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le] at ht
    rw [mul_comm]
    exact (lt_inv_mul_iff₀ ht0).mp ht |>.le
  · have hp := norm_pos_iff.mpr h
    refine ⟨‖f 0‖ / 2, half_pos hp, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)),
      (hf.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (half_lt_self hp))] with t ht hft
    exact (mul_le_of_le_one_right (half_pos hp).le (le_of_lt ht)).trans (le_of_lt hft)

private theorem factor_lower (a b : ℂ) (hab : a = 1 → b ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ε * t ≤ ‖1 - (a * Complex.exp ((t : ℂ) * b))⁻¹‖ := by
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    have hd := Complex.ofRealCLM.hasDerivAt (x := 0)
    rw [show Complex.ofRealCLM 1 = 1 by simp] at hd
    exact hd
  have hd := (((hi.mul_const (-b)).cexp.const_mul a⁻¹).const_sub (1 : ℂ))
  have h := linear_lower hd (by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_eq_zero,
      one_eq_inv, one_mul]
    intro ha
    simp [ha, hab ha])
  simpa only [mul_neg, Complex.exp_neg, mul_inv] using h

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}

namespace Wall
variable (L : Wall R H H' P P')
set_option maxHeartbeats 1200000

/-- The lift to the transformed Cartan follows an exponential ray for small positive parameters. -/
def OnRay (y : R.rhoCover H' P') (X : R.cartanZeroLieAlgebra H') : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), L.z t = y * R.rhoCoverExp L.connected L.cartan' L.pos' (t • X)

/-- The simple wall hypothesis gives regular points arbitrarily close along the split axis. -/
theorem regular_split : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ᶠ r in 𝓝[>] (0 : ℝ), L.along t r ∈ R.rhoCoverRegularSet H' P' := by
  filter_upwards [L.simple] with t ht
  obtain ⟨b, D, _, _, _, _, hb⟩ := cayleySignedDenominator 𝔸 G R L.connected H L.cartan
    L.α L.imaginary L.T L.Y L.V L.normal L.plane L.bracket H' L.split L.project L.kernel
    L.vector L.formula L.cartan' P L.pos (L.s t) ht.1 ht.2.1 P' L.pos' (L.z t) ht.2.2.1 ht.2.2.2
  have hz : Tendsto (fun r : ℝ => ((0 : R.cartanZeroLieAlgebra H), r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [hz.eventually hb, self_mem_nhdsWithin] with r hr hr0
  simpa only [along, map_zero, zero_add] using (hr (ne_of_gt hr0)).2.1

variable {L} {y : R.rhoCover H' P'} {X : R.cartanZeroLieAlgebra H'}

/-- One slope avoids all the vanishing root hyperplanes at the limiting point. -/
theorem OnRay.slope (h : L.OnRay y X) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ β ∈ P', (R.cartanRootCharacter H' β y.val.1 : ℂ) = 1 →
      β (R.cartanZeroToCartan H' (X + r • L.split)) ≠ 0 := by
  obtain ⟨t, hzt, ht⟩ := (h.and L.regular_split).exists
  obtain ⟨s, hs⟩ := ht.exists
  have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ β ∈ P', (R.cartanRootCharacter H' β y.val.1 : ℂ) = 1 →
      β (R.cartanZeroToCartan H' (X + r • L.split)) ≠ 0 := by
    rw [Finset.eventually_all]
    intro β hβ
    have hb := (L.pos'.1 β).mpr (.inl hβ)
    by_cases hz : β (R.cartanZeroToCartan H' X) = 0
    · filter_upwards [self_mem_nhdsWithin] with r hr h1 he
      have he' : β (R.cartanZeroToCartan H' L.split) = 0 := by
        rw [map_add, map_add, hz, zero_add, map_smul, map_smul] at he
        exact (smul_eq_zero.mp he).resolve_left (ne_of_gt hr)
      apply hs β hβ
      rw [along, hzt, ← mul_rhoCoverExp_add L.connected L.cartan' L.pos',
        cartanRootCharacter_mul_rhoCoverExp L.connected L.cartan' L.pos' hb]
      simp only [h1, map_add, map_smul, hz, he', smul_zero, add_zero, Complex.exp_zero, one_mul]
    · have hc : Continuous (fun r : ℝ => β (R.cartanZeroToCartan H' X) +
          r • β (R.cartanZeroToCartan H' L.split)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 := hc.continuousAt (x := 0) |>.eventually_ne (y := 0) (by simpa using hz)
      filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with r hr _
      simpa only [map_add, map_smul] using hr
  obtain ⟨r, hr, hr'⟩ := (hne.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨r, hr', hr⟩

variable (L y X)

/-- A straight ray in the exponential chart on the transformed rho cover. -/
def ray (t : ℝ) : R.rhoCover H' P' :=
  y * R.rhoCoverExp L.connected L.cartan' L.pos' (t • X)

theorem ray_tendsto : Tendsto (L.ray y X) (𝓝[>] 0) (𝓝 y) := by
  have h : Continuous (L.ray y X) := continuous_const.mul
    ((R.continuous_rhoCoverExp L.connected L.cartan' L.pos').comp
      (continuous_id.smul continuous_const))
  simpa only [ray, zero_smul, rhoCoverExp_zero L.connected L.cartan' L.pos', mul_one]
    using h.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Each positive root costs at most one power of the ray parameter. -/
theorem denominator_lower (hne : ∀ β ∈ P', (R.cartanRootCharacter H' β y.val.1 : ℂ) = 1 →
      β (R.cartanZeroToCartan H' X) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), L.ray y X t ∈ R.rhoCoverRegularSet H' P' ∧
      ε * t ^ P'.card ≤ ‖R.weylDenominator H' P' (L.ray y X t)‖ := by
  classical
  let a := fun (β : H' →ₗ[ℝ] ℂ) (t : ℝ) =>
    (R.cartanRootCharacter H' β (L.ray y X t).val.1 : ℂ)
  have hf : ∀ β ∈ P', ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ε * t ≤ ‖1 - (a β t)⁻¹‖ := by
    intro β hβ
    obtain ⟨ε, hε, hb⟩ := factor_lower _ _ (hne β hβ)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hb] with t ht
    rw [show a β t = _ from cartanRootCharacter_mul_rhoCoverExp L.connected L.cartan'
      L.pos' ((L.pos'.1 β).mpr (.inl hβ)) y (t • X), map_smul, map_smul, Complex.real_smul]
    exact ht
  choose! e he he' using hf
  let b := fun z : R.rhoCover H' P' => (z.val.2 : ℂ)
  have hb : Continuous b := Units.continuous_val.comp continuous_subtype_val.snd
  have hp : 0 < ‖b y‖ := norm_pos_iff.mpr y.val.2.ne_zero
  refine ⟨‖b y‖ / 2 * ∏ β ∈ P', e β, mul_pos (half_pos hp) (Finset.prod_pos he), ?_⟩
  filter_upwards [(hb.continuousAt.tendsto.comp (L.ray_tendsto y X)).norm.eventually
    (lt_mem_nhds (half_lt_self hp)), (P'.eventually_all.mpr he'), self_mem_nhdsWithin]
      with t ht hβ ht0
  change 0 < t at ht0
  constructor
  · intro β hm ha
    have hpos := (mul_pos (he β hm) ht0).trans_le (hβ β hm)
    change a β t = 1 at ha
    simp [ha] at hpos
  · simp only [weylDenominator, norm_mul, norm_prod, Units.val_inv_eq_inv_val]
    rw [mul_assoc]
    apply mul_le_mul (le_of_lt ht) _ (mul_nonneg (Finset.prod_pos he).le (pow_nonneg ht0.le _))
      (norm_nonneg _)
    have hprod := Finset.prod_le_prod₀ (fun β hm => (mul_pos (he β hm) ht0).le) hβ
    simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hprod

variable {L y X}
theorem OnRay.pole (h : L.OnRay y X) {c : ℝ → ℂ} (hc : L.Factor c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ P'.card * ‖c t‖ ≤ K := by
  obtain ⟨r, hr, hne⟩ := h.slope
  let Y := X + r • L.split
  have he : (fun t => L.along t (t * r)) =ᶠ[𝓝[>] 0] L.ray y Y := by
    filter_upwards [h] with t ht
    rw [along, ht, ← mul_rhoCoverExp_add L.connected L.cartan' L.pos', ray]
    simp only [Y, smul_add, mul_smul]
  obtain ⟨ε, hε, hl⟩ := L.denominator_lower y Y hne
  apply hc.pole_of_denominator ((L.ray_tendsto y Y).congr' he.symm) hε
  filter_upwards [he, hl, self_mem_nhdsWithin] with t ht htl ht0
  change 0 < t at ht0
  rw [ht]
  exact ⟨⟨mul_nonneg ht0.le hr.1.le, mul_le_of_le_one_right ht0.le hr.2.le⟩, htl⟩

open ArchOrbital.Chamber
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {x : A.Q}

/-- The scalar in the jump formula can be absorbed in a word on a transformed ray. -/
theorem OnRay.word (h : L.OnRay y X) (F : L.Test)
    (hw : ∀ l, B.Word x (fun t => R.rhoCoverIteratedDerivative H' P' l F.extend (L.z t)))
    (w : List (R.cartanZeroLieAlgebra H)) (j : ℝ → ℂ) (hj : L.Trace F w j) : B.Word x j := by
  obtain ⟨c, hc⟩ := L.exists_factor
  obtain ⟨K, hk, hp⟩ := h.pole hc
  exact hc.word hk hp F hw w j hj

end Wall
end Langlands.Endoscopy.GeometricTransfer.Cayley
