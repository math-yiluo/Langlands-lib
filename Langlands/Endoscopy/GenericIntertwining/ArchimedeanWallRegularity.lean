import Langlands.Automorphic.GroupSchemeUniformGrowthHolomorphy
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Removing poles in a smooth picture using a weaker norm -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

universe u

variable {E : Type u} [AddCommGroup E] [Module ℂ E]

private theorem realize (p : Seminorm ℂ E) :
    ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B)
      (L : E →ₗ[ℂ] B), ∀ v, ‖L v‖ = p v := by
  let : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun a b => (map_smul_eq_mul p a b).le }
  let L : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  exact ⟨_, inferInstance, inferInstance, inferInstance, L.toLinearMap, L.norm_map⟩

variable [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]

private theorem slope_limit {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    (f : ℂ → E) (hf : ∀ l : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (f z)) U) :
    ∃ v, Tendsto (fun z => (z - a)⁻¹ • (f z - f a)) (𝓝[≠] a) (𝓝 v) := by
  let q (z : ℂ) := (z - a)⁻¹ • (f z - f a)
  apply cauchy_map_iff_exists_tendsto.mp
  refine (IsUniformAddGroup.cauchy_map_iff_tendsto _ q).mpr ⟨inferInstance, ?_⟩
  apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
  rintro ⟨p, hp⟩ ε hε
  obtain ⟨B, hB, hN, hC, L, hL⟩ := realize p
  have hc : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [hL]
    simpa using hp.tendsto 0
  let T : E →L[ℂ] B := ⟨L, hc⟩
  have han : AnalyticOnNhd ℂ (fun z => T (f z)) U :=
    Langlands.Analysis.analyticOnNhd_of_dual_differentiable hU (fun l => hf (l.comp T))
  have h := (han a ha).differentiableAt.hasDerivAt.tendsto_slope
  have hq : Tendsto (fun z => T (q z)) (𝓝[≠] a) (𝓝 (deriv (fun z => T (f z)) a)) := by
    exact h.congr (fun z => by simp only [q, map_smul, map_sub, slope_def_module])
  have hd := ((hq.comp tendsto_fst).sub (hq.comp tendsto_snd)).norm
  rw [sub_self, norm_zero] at hd
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with w hw
  change p (q w.1 - q w.2 - 0) < ε
  rw [sub_zero, ← hL, map_sub]
  exact hw

/-- A pole bound for a curve in a fixed smooth picture. All the tests use
one neighbourhood, one power and one vector-valued numerator. -/
def HasPoleBound {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (f : ℂ → V) (a : ℂ) : Prop :=
  ∃ (U : Set ℂ) (n : ℕ) (g : ℂ → V), IsOpen U ∧ a ∈ U ∧
    (∀ l : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (g z)) U) ∧
    ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ n • f z

section PoleBound

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {a : ℂ} {f g : ℂ → V} {c : ℂ → ℂ}

/-- A weakly holomorphic curve has pole bound zero. -/
theorem HasPoleBound.of_weak {U : Set ℂ} (hU : IsOpen U) (ha : a ∈ U)
    (hf : ∀ l : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (f z)) U) :
    HasPoleBound f a := by
  refine ⟨U, 0, f, hU, ha, hf, ?_⟩
  simp

theorem HasPoleBound.congr (hf : HasPoleBound f a) (he : f =ᶠ[𝓝[≠] a] g) :
    HasPoleBound g a := by
  obtain ⟨U, n, F, hU, ha, hF, h⟩ := hf
  refine ⟨U, n, F, hU, ha, hF, ?_⟩
  filter_upwards [h, he] with z hz hfg
  rw [hz, hfg]

/-- Multiplication by a meromorphic scalar preserves a common pole bound. -/
theorem HasPoleBound.smul (hf : HasPoleBound f a) (hc : MeromorphicAt c a) :
    HasPoleBound (fun z => c z • f z) a := by
  obtain ⟨U, n, F, hU, ha, hF, h⟩ := hf
  obtain ⟨m, hm⟩ := hc
  let d (z : ℂ) := (z - a) ^ m * c z
  have hd : AnalyticAt ℂ d a := hm
  let S := {z | AnalyticAt ℂ d z}
  refine ⟨S ∩ U, m + n, fun z => d z • F z, (isOpen_analyticAt ℂ d).inter hU,
    ⟨hd, ha⟩, fun l => ?_, ?_⟩
  · simp only [map_smul, smul_eq_mul]
    exact (show DifferentiableOn ℂ d (S ∩ U) from fun z hz =>
      (show AnalyticAt ℂ d z from hz.1).differentiableAt.differentiableWithinAt).mul
        ((hF l).mono inter_subset_right)
  filter_upwards [h] with z hz
  dsimp only [d]
  rw [hz, smul_smul, pow_add, smul_smul, mul_right_comm]

/-- A scalar analytic denominator nonvanishing as a germ suffices. -/
theorem HasPoleBound.of_denominator {U : Set ℂ} (hU : IsOpen U) (ha : a ∈ U)
    (hg : ∀ l : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (g z)) U)
    (hc : AnalyticAt ℂ c a) (hne : ¬ c =ᶠ[𝓝 a] 0)
    (he : ∀ᶠ z in 𝓝[≠] a, g z = c z • f z) : HasPoleBound f a := by
  refine ((HasPoleBound.of_weak hU ha hg).smul hc.meromorphicAt.inv).congr ?_
  filter_upwards [he, hc.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne] with z hz hn
  rw [hz, Pi.inv_apply, inv_smul_smul₀ hn]

end PoleBound

private theorem divide {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    (g : ℂ → E) (hg : ∀ l : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (g z)) U)
    (hz : g a = 0) :
    ∃ h : ℂ → E, (∀ l : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (h z)) U) ∧
      ∀ z, z ≠ a → h z = (z - a)⁻¹ • g z := by
  obtain ⟨v, hv⟩ := slope_limit hU ha g hg
  let h (z : ℂ) := if z = a then v else (z - a)⁻¹ • g z
  refine ⟨h, fun l => ?_, fun z hn => ite_eq_right hn⟩
  have hd : HasDerivAt (fun z => l (g z)) (l v) a := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    exact ((l.continuous.tendsto v).comp hv).congr (fun z => by
      simp only [Function.comp_apply, map_smul, map_sub, slope_def_module])
  have heq : (fun z => l (h z)) = dslope (fun z => l (g z)) a := by
    funext z
    by_cases hn : z = a
    · rw [hn, dslope_same, hd.deriv, show h a = v from ite_eq_left rfl]
    · rw [show h z = _ from ite_eq_right hn, dslope_of_ne _ hn, slope_def_module, hz, map_zero,
        sub_zero, map_smul]
  rw [heq]
  exact (Complex.differentiableOn_dslope (hU.mem_nhds ha)).mpr (hg l)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Boundedness along any approach to the puncture in a weaker Banach norm
removes the pole in the original complete polynormable space. -/
theorem HasPoleBound.remove {f : ℂ → E} {a : ℂ} (hf : HasPoleBound f a)
    (J : E →L[ℂ] H) (hJ : Function.Injective J)
    {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓝[≠] a) {C : ℝ}
    (hb : ∀ᶠ z in l, ‖J (f z)‖ ≤ C) :
    ∃ g : ℂ → E, g =ᶠ[𝓝[≠] a] f ∧ (∀ L : E →L[ℂ] ℂ, AnalyticAt ℂ (fun z => L (g z)) a) ∧
      AnalyticAt ℂ (fun z => J (g z)) a := by
  obtain ⟨U, n, g, hU, ha, hg, he⟩ := hf
  induction n generalizing g with
  | zero =>
    refine ⟨g, ?_, (fun L => (hg L).analyticOnNhd hU _ ha), ?_⟩
    · simpa only [EventuallyEq, pow_zero, one_smul] using he
    exact Langlands.Analysis.analyticOnNhd_of_dual_differentiable hU
      (fun L => hg (L.comp J)) _ ha
  | succ n ih =>
    have hlim : Tendsto (fun z => J (g z)) l (𝓝 0) := by
      have ht : Tendsto (fun z => z - a) l (𝓝 0) := by
        simpa using (tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)).sub_const a
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun z => ‖z - a‖ ^ (n + 1) * C) ?_ ?_
      · filter_upwards [he.filter_mono hl, hb] with z hgz hbound
        rw [hgz, map_smul, norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left hbound (by positivity)
      · simpa using (ht.norm.pow (n + 1)).mul_const C
    have han : AnalyticOnNhd ℂ (fun z => J (g z)) U :=
      Langlands.Analysis.analyticOnNhd_of_dual_differentiable hU (fun L => hg (L.comp J))
    have hz : g a = 0 := hJ ((tendsto_nhds_unique
      ((han a ha).continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)) hlim).trans
        (map_zero J).symm)
    obtain ⟨h, hh, hdiv⟩ := divide hU ha g hg hz
    refine ih h hh ?_
    filter_upwards [he, self_mem_nhdsWithin] with z hgz hn
    rw [hdiv z hn, hgz, pow_succ', mul_smul, inv_smul_smul₀ (sub_ne_zero.mpr hn)]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
