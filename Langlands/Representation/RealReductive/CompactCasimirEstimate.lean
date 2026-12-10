import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A uniform displacement estimate from the compact Casimir
-/

noncomputable section

open Filter Set TensorProduct Topology
open scoped InnerProductSpace
open Langlands.LinearLieGroup

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem subsingleton_pSpace [CompactSpace G] : Subsingleton R.pSpace := by
  let e := GlobalizationGroupLaw.cartanHomeomorph R
  let f : G → ℝ := fun g => ‖(e.symm g).2‖
  have hf : Continuous f := (continuous_snd.comp e.symm.continuous).norm
  obtain ⟨B, hB⟩ := (isCompact_univ (X := G)).bddAbove_image hf.continuousOn
  have hz (x : R.pSpace) : x = 0 := by
    by_contra hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let c := (max B 0 + 1) / ‖x‖
    have hc : 0 ≤ c := div_nonneg (by positivity) hpos.le
    have hbound : f (e (1, c • x)) ≤ B := hB ⟨_, mem_univ _, rfl⟩
    have hnorm : f (e (1, c • x)) = max B 0 + 1 := by
      simp only [f, e.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact div_mul_cancel₀ _ hpos.ne'
    linarith [le_max_left B 0]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem exists_compact_casimir_basis [CompactSpace G] :
    ∃ (n : ℕ) (Y : Module.Basis (Fin n) ℝ R.lieAlgebra),
      R.casimir Y (fun _ => -1) ∈ R.envelopingCenter := by
  have : Subsingleton R.pSpace := subsingleton_pSpace R
  obtain ⟨n, Y, _, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  refine ⟨n, Y, R.casimir_mem_envelopingCenter hY (s := fun _ => -1) ?_ (by simp)⟩
  intro i
  rcases hs i with ⟨_, hp⟩ | ⟨_, hk⟩
  · have hz : (⟨Y i, hp⟩ : R.pSpace) = 0 := Subsingleton.elim _ _
    exact (Y.ne_zero i (congrArg Subtype.val hz)).elim
  · simpa only [neg_smul, one_smul] using R.mem_realKAlgebra.mp hk

/-- The inclusion of the Harish-Chandra vectors into the original Hilbert space. -/
def harishChandraVector (H : HilbertRepresentation.{v, w} G) :
    harishChandraSpace R H.toFrechet →ₗ[ℂ] H.Space where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R} {H : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R H.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R H.toFrechet)}

private theorem hasDerivAt_harishChandraVector
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ) (X : R.lieAlgebra)
    (x : harishChandraSpace R H.toFrechet) (t : ℝ) :
    HasDerivAt (fun s : ℝ => H.action (R.exp (s • X)) (harishChandraVector R H x))
      (H.action (R.exp (t • X)) (harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x))) t :=
  hasDerivAt_action_exp_smul H (hasLieDerivativeFrechet_dπ hHC X x) t

private theorem inner_lieAction_add (hH : H.IsUnitary)
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ)
    (X : R.lieAlgebra) (x y : harishChandraSpace R H.toFrechet) :
    ⟪harishChandraVector R H x, harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y)⟫_ℂ +
      ⟪harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x), harishChandraVector R H y⟫_ℂ = 0 := by
  have hx := hasDerivAt_harishChandraVector hHC X x 0
  have hy := hasDerivAt_harishChandraVector hHC X y 0
  have hd := hx.inner ℂ hy
  have heq : (fun t : ℝ => ⟪H.action (R.exp (t • X)) (harishChandraVector R H x),
      H.action (R.exp (t • X)) (harishChandraVector R H y)⟫_ℂ) =
        fun _ => ⟪harishChandraVector R H x, harishChandraVector R H y⟫_ℂ :=
    funext fun _ => hH _ _ _
  rw [heq] at hd
  simpa only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] using
    hd.unique (hasDerivAt_const (0 : ℝ) ⟪harishChandraVector R H x, harishChandraVector R H y⟫_ℂ)

private theorem casimir_energy (hH : H.IsUnitary)
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ)
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : HasSpecifiedInfinitesimalCharacter R dπ χ)
    {n : ℕ} (Y : Fin n → R.lieAlgebra) (hc : R.casimir Y (fun _ => -1) ∈ R.envelopingCenter)
    (x : harishChandraSpace R H.toFrechet) (hx : ‖harishChandraVector R H x‖ = 1) :
    ∑ i, ‖harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y i) x)‖ ^ 2 = (χ ⟨_, hc⟩).re := by
  let D := fun i => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y i)
  let z : R.envelopingCenter := ⟨_, hc⟩
  have hz := congrArg (fun T : Module.End ℂ (harishChandraSpace R H.toFrechet) =>
    harishChandraVector R H (T x)) (hχ z)
  have hsum : ∑ i, -harishChandraVector R H (D i (D i x)) =
      (χ z) • harishChandraVector R H x := by
    change harishChandraVector R H
      (UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y (fun _ => -1)) x) =
        harishChandraVector R H
          ((algebraMap ℂ (Module.End ℂ (harishChandraSpace R H.toFrechet)) (χ z)) x) at hz
    rw [R.lift_casimir] at hz
    simpa only [Algebra.algebraMap_eq_smul_one, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.neg_apply, Module.End.mul_apply, map_sum,
      map_smul, map_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, D] using hz
  have hnorm : ⟪harishChandraVector R H x, harishChandraVector R H x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  calc
    ∑ i, ‖harishChandraVector R H (D i x)‖ ^ 2 =
        ∑ i, (-⟪harishChandraVector R H x, harishChandraVector R H (D i (D i x))⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := eq_neg_of_add_eq_zero_right (inner_lieAction_add hH hHC (Y i) x (D i x))
      change ⟪harishChandraVector R H (D i x), harishChandraVector R H (D i x)⟫_ℂ =
        -⟪harishChandraVector R H x, harishChandraVector R H (D i (D i x))⟫_ℂ at h
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
      rfl
    _ = (χ z).re := by
      simpa only [inner_sum, inner_neg_right, Complex.re_sum, inner_smul_right,
        hnorm, mul_one] using congrArg (fun y : H.Space =>
          (⟪harishChandraVector R H x, y⟫_ℂ).re) hsum

/-- In a compact real reductive group, a central character gives a common neighborhood on
which all its unitary Harish-Chandra vectors are displaced by at most half their unit norm. -/
theorem exists_uniform_unit_displacement [CompactSpace G]
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ (H : HilbertRepresentation.{v, w} G), H.IsUnitary →
        HasInfinitesimalCharacterOnHarishChandraModule R H.toFrechet χ →
        ∀ x : harishChandraSpace R H.toFrechet, ‖harishChandraVector R H x‖ = 1 →
          ∀ g ∈ U, ‖H.action g (harishChandraVector R H x) - harishChandraVector R H x‖ ≤ 1 / 2 := by
  classical
  obtain ⟨n, Y, hC⟩ := exists_compact_casimir_basis R
  let z : R.envelopingCenter := ⟨_, hC⟩
  let B : ℝ := 1 + ‖χ z‖
  let b : R.lieAlgebra → ℝ := fun X => (∑ i, |Y.repr X i|) * B
  have hcont : Continuous b := by
    refine (continuous_finsetSum _ fun i _ => ?_).mul continuous_const
    exact (Y.coord i).continuous_of_finiteDimensional.abs
  have h0 : b 0 = 0 := by simp [b]
  let e := R.expChart 1
  have he : (1 : G) ∈ e.source := R.expChartedSpace.mem_chart_source 1
  have hU : e.source ∩ e ⁻¹' {r : R.lieAlgebra | b r < 1 / 2} ∈ 𝓝 (1 : G) := by
    refine inter_mem (e.open_source.mem_nhds he) ((e.continuousAt he) ?_)
    apply (isOpen_lt hcont continuous_const).mem_nhds
    change b (R.expChart 1 1) < 1 / 2
    rw [R.expChart_self, h0]
    norm_num
  obtain ⟨U, hUle, hUopen, hUone⟩ := mem_nhds_iff.mp hU
  refine ⟨U, hUopen, hUone, ?_⟩
  rintro H hH ⟨ρ, dπ, hHC, hχ⟩ x hx g hg
  have hg' := hUle hg
  let X := e g
  have hge : R.exp X = g := by
    have h := e.left_inv hg'.1
    rwa [R.expChart_symm_apply, one_mul] at h
  have hB (i : Fin n) : ‖harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y i) x)‖ ≤ B := by
    have hsq := Finset.single_le_sum
      (f := fun i => ‖harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y i) x)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [casimir_energy hH hHC hχ Y hC x hx] at hsq
    have hle := Complex.re_le_norm (χ z)
    change _ ≤ (χ z).re at hsq
    apply le_of_sq_le_sq _ (by dsimp [B]; positivity)
    dsimp [B]
    nlinarith [norm_nonneg (χ z), sq_nonneg (‖χ z‖ : ℝ)]
  have hD : ‖harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x)‖ ≤ b X := by
    have hsum : harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        ∑ i, (Y.repr X i : ℂ) • harishChandraVector R H (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y i) x) := by
      conv_lhs => rw [← Y.sum_repr X]
      simp only [dπ_one_tmul_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [hsum]
    apply (norm_sum_le _ _).trans
    dsimp only [b]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
  have hd := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := b X)
    (fun s _ => (hasDerivAt_harishChandraVector hHC X x s).hasDerivWithinAt)
    (fun s _ => by
      rw [H.norm_action_of_isUnitary hH]
      exact hD)
  have hb : b X < 1 / 2 := hg'.2
  simp only [one_smul, zero_smul, R.exp_zero, map_one, one_apply_eq_self, hge] at hd
  exact hd.trans hb.le

end Langlands.RealReductive
