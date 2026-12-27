import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyScalar
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Controlling the jump scalar by a lower bound off the wall -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley

/-- Along a family of segments indexed by `t`, the derivatives are uniformly
bounded and the products with the scalar are bounded at the left endpoints. -/
structure Segments (c : ℝ → ℂ) (f : ℕ → ℝ → ℝ → ℂ) : Prop where
  derivative : ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 t, HasDerivAt (f j t) (f (j+1) t r) r
  bounded : ∀ j, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 t, ‖f j t r‖ ≤ M
  initial : ∀ j, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖c t‖ * ‖f j t 0‖ ≤ M

namespace Segments
variable {c : ℝ → ℂ} {f : ℕ → ℝ → ℝ → ℂ}

theorem estimate (h : Segments c f) (n j : ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 t,
      ‖c t * f j t r‖ ≤ C + M * t ^ n * ‖c t‖ := by
  induction n generalizing j with
  | zero =>
    obtain ⟨M, hb⟩ := h.bounded j
    refine ⟨0, |M|, le_rfl, abs_nonneg _, ?_⟩
    filter_upwards [hb] with t ht r hr
    rw [pow_zero, mul_one, zero_add, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((ht r hr).trans (le_abs_self _)) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨C, M, hC, hM, hb⟩ := ih (j+1)
    obtain ⟨D, hd⟩ := h.initial j
    refine ⟨C + |D|, M, by positivity, hM, ?_⟩
    filter_upwards [hb, hd, h.derivative j, self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht h₀ hh hp h₁ r hr
    change 0 < t at hp
    have hl := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => ((hh s hs).const_mul (c t)).hasDerivWithinAt)
      (fun s hs => ht s (Ico_subset_Icc_self hs)) r hr
    rw [sub_zero] at hl
    calc
      _ ≤ ‖c t * f j t r - c t * f j t 0‖ + ‖c t * f j t 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (C + M * t ^ n * ‖c t‖) * t + |D| := by
        apply add_le_add (hl.trans (mul_le_mul_of_nonneg_left hr.2 (by positivity)))
        rw [norm_mul]
        exact h₀.trans (le_abs_self _)
      _ = C * t + |D| + M * t ^ (n + 1) * ‖c t‖ := by ring
      _ ≤ _ := add_le_add_left (add_le_add_left (mul_le_of_le_one_right hC h₁.le) _) _

/-- A lower bound at even one point of each segment suffices. -/
theorem pole (h : Segments c f) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Icc 0 t, δ * t ^ n ≤ ‖f 0 t r‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * ‖c t‖ ≤ K := by
  obtain ⟨C, M, hC, hM, he⟩ := h.estimate (n+1) 0
  refine ⟨C / (δ/2), by positivity, ?_⟩
  have ht : Tendsto (fun t : ℝ => M * t) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := M)).mul h₀
  filter_upwards [he, hl, self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (half_pos hδ))]
    with t hb hh hp hm
  change 0 < t at hp
  obtain ⟨r, hr, hu⟩ := hh
  have hi := hb r hr
  rw [norm_mul] at hi
  have h₁ := (mul_le_mul_of_nonneg_left hu (norm_nonneg (c t))).trans hi
  have h₂ := mul_le_mul_of_nonneg_right hm.le (show 0 ≤ t ^ n * ‖c t‖ by positivity)
  apply (le_div_iff₀ (half_pos hδ)).mpr
  rw [pow_succ] at h₁
  linarith only [h₁, h₂]
end Segments

namespace Wall
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.RealReductive.Jump
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] haar haarH haarH' right right'
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}
  (L : Wall R H H' P P')

local notation "U'" => R.rhoCoverImaginaryRegularSet H' P'
local notation "D'" => R.rhoCoverDerivative H' P'
local notation "W'" => R.rhoCoverIteratedDerivative H' P'

def along (t r : ℝ) : R.rhoCover H' P' :=
  L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' (r • L.split)

def splitWord (F : L.Test) (j : ℕ) (t r : ℝ) : ℂ :=
  W' (List.replicate j L.split) F.extend (L.along t r)

theorem regular_along {t : ℝ} (ht : L.z t ∈ U') (r : ℝ) : L.along t r ∈ U' := by
  have hv : (R.cartanZeroToCartan H' L.split : R.lieAlgebra) = L.V :=
    Subtype.ext ((R.coe_cartanZeroToCartan_apply H' L.split).trans L.vector)
  intro β hβ hi
  have hz : β (R.cartanZeroToCartan H' L.split) = 0 :=
    Complex.ext (hi.2 _) (cartanRoot_im_eq_zero_of_mem_pSpace L.cartan' hi.1 _
      (hv.symm ▸ L.plane.2.1))
  rw [along, cartanRootCharacter_mul_rhoCoverExp L.connected L.cartan' L.pos' hi.1,
    map_smul, map_smul, hz, smul_zero, Complex.exp_zero, mul_one]
  exact ht β hβ hi

theorem split_eq (F : L.Test) (j : ℕ) (t : ℝ) :
    L.transformedWord F (List.replicate j L.T) t = Complex.I ^ j * L.splitWord F j t 0 := by
  have hp : L.project L.T = 0 := by
    apply Subtype.ext
    simp [L.formula, L.normal]
  have h (j : ℕ) (z : R.rhoCover H' P') :
      (List.replicate j L.T).foldr (Langlands.RealReductive.Jump.twist L.split L.axis L.project)
        F.extend z = Complex.I ^ j * W' (List.replicate j L.split) F.extend z := by
    induction j generalizing z with
    | zero => simp [rhoCoverIteratedDerivative]
    | succ j ih =>
      have ha : L.axis L.T = 1 := L.normal
      simp only [List.replicate_succ, List.foldr_cons, Langlands.RealReductive.Jump.twist,
        Pi.add_apply, Pi.smul_apply, hp, ha, Complex.ofReal_one, mul_one, smul_eq_mul,
        rhoCoverIteratedDerivative, rhoCoverDerivative,
        rhoCoverExtend_rhoCoverCurve L.connected L.cartan' L.pos', smul_zero, deriv_const,
        zero_add]
      simp only [ih, rhoCoverIteratedDerivative, deriv_const_mul_field, pow_succ', mul_assoc]
  simpa [transformedWord, splitWord, along, rhoCoverExp_zero L.connected L.cartan' L.pos']
    using h j (L.z t)

set_option maxHeartbeats 1600000

theorem split_deriv (F : L.Test) (j : ℕ) {t : ℝ} (ht : L.z t ∈ U') (r : ℝ) :
    HasDerivAt (L.splitWord F j t) (L.splitWord F (j+1) t r) r := by
  let f := W' (List.replicate j L.split) F.extend
  have hs : R.IsRhoCoverSmoothOn H' P' U' f := by
    unfold f
    induction j with
    | zero => exact F.smooth
    | succ j ih =>
      rw [List.replicate_succ]
      exact smoothD L.connected L.cartan' L.pos' ih L.split
  have hd : DifferentiableAt ℝ (L.splitWord F j t) r := by
    have he := contDiffAt_mul_rhoCoverExp L.connected L.cartan' L.pos' hs (L.z t) (L.regular_along ht r)
    exact (he.differentiableAt (by simp)).comp (f := fun s : ℝ => s • L.split) r
      ((hasDerivAt_id' r).smul_const L.split).differentiableAt
  suffices L.splitWord F (j+1) t r = deriv (L.splitWord F j t) r by
    rw [this]
    exact hd.hasDerivAt
  unfold splitWord
  rw [List.replicate_succ]
  change D' L.split f (L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' (r • L.split)) = _
  rw [rhoCoverDerivative_mul_rhoCoverExp L.connected L.cartan' L.pos']
  have h := deriv_comp_const_add (L.splitWord F j t) r 0
  unfold splitWord along at h
  simpa only [f, add_smul, add_zero, along] using h

variable {L} {c : ℝ → ℂ}

theorem Factor.segments (hc : L.Factor c) (F : L.Test) : Segments c (L.splitWord F) where
  derivative j := L.simple.mono fun _ ht r _ => L.split_deriv F j ht.2.2.2 r
  bounded j := by
    obtain ⟨M, hM⟩ := bounded_word L.connected L.cartan' L.pos' L.d L.μ L.h' L.ν'
      L.compatible' F.schwartz F.smooth F.agrees (List.replicate j L.split)
    exact ⟨M, L.simple.mono fun _ ht r _ => hM _ (L.regular_along ht.2.2.2 r)⟩
  initial j := by
    simpa only [split_eq, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul] using
      hc.bound F (List.replicate j L.T)

theorem Factor.pole (hc : L.Factor c) (F : L.Test) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Icc 0 t, δ * t ^ n ≤ ‖F.extend (L.along t r)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ n * ‖c t‖ ≤ K :=
  (hc.segments F).pole hδ hl

end Wall
end Langlands.Endoscopy.GeometricTransfer.Cayley
