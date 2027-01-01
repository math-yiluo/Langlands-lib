import Langlands.Stabilization.Ordinary.Spectral.ProbeColumns

/-! Continuous probes of a locally integrable density on the regular set. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open scoped Classical CompactlySupported Topology

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

variable {Z : Type*} [TopologicalSpace Z]

/-- The parameters on which the density is regular are detected by a
positive value of the continuous function `disc`. -/
structure RegularDensity (Z : Type*) [TopologicalSpace Z] where
  disc : C(Z, ℝ)
  value : Z → ℂ
  regular : ContinuousOn value {z | 0 < disc z}

namespace RegularDensity

variable (D : RegularDensity Z)

private def cutoff (n : ℕ) : C(Z, ℝ) :=
  ⟨fun z => min 1 (max 0 ((n : ℝ) * D.disc z - 1)), by fun_prop⟩

/-- The cutoff vanishes on a neighborhood of every singular parameter. -/
def probe (n : ℕ) : C(Z, ℂ) where
  toFun z := D.cutoff n z • D.value z
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : 0 < D.disc z
    · exact (D.cutoff n).continuous.continuousAt.smul
        (D.regular.continuousAt (D.disc.continuous.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hz))
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    have h : (n : ℝ) * D.disc z < 1 :=
      lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hz)) zero_lt_one
    filter_upwards [(continuous_const.mul D.disc.continuous).continuousAt.eventually
      (gt_mem_nhds h)] with x hx
    have hx' : (n : ℝ) * D.disc x - 1 ≤ 0 := sub_nonpos.mpr (le_of_lt hx)
    simp [cutoff, max_eq_left hx']

theorem probe_le (n : ℕ) (z : Z) : ‖D.probe n z‖ ≤ ‖D.value z‖ := by
  have h : D.cutoff n z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  change ‖D.cutoff n z • D.value z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

theorem eventually_probe (z : Z) (hz : 0 < D.disc z) :
    ∀ᶠ n in atTop, D.probe n z = D.value z := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / D.disc z))]
    with n hn
  have h : (1 : ℝ) ≤ n * D.disc z - 1 := by linarith [(div_le_iff₀ hz).mp hn]
  have he : D.cutoff n z = 1 := min_eq_left (le_trans h (le_max_right ..))
  change D.cutoff n z • D.value z = _
  rw [he,one_smul]

section Moments

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure Y) (p : C(Y, Z))

/-- Local integrability and conull regularity are required on the integration
space itself. -/
def Good : Prop := LocallyIntegrable (D.value ∘ p) μ ∧ ∀ᵐ y ∂μ, 0 < D.disc (p y)

/-- A common compact support and bound on the tests give a common bound on
all probe moments, even if the density is unbounded. -/
theorem moments (h : D.Good μ p) {X : Type*} (t : X → Y → ℂ) (ht : ∀ x, Continuous (t x))
    {K : Set Y} (hk : IsCompact K) (hs : ∀ x, Function.support (t x) ⊆ K)
    {B : ℝ} (hb : ∀ x y, ‖t x y‖ ≤ B) :
    (∀ x, Tendsto (fun n => ∫ y, t x y * D.probe n (p y) ∂μ) atTop
      (𝓝 (∫ y, t x y * D.value (p y) ∂μ))) ∧
    ∃ A : ℝ, ∀ n x, ‖∫ y, t x y * D.probe n (p y) ∂μ‖ ≤ A := by
  let b := K.indicator (fun y => B * ‖D.value (p y)‖)
  have hi : Integrable b μ :=
    IntegrableOn.integrable_indicator ((h.1.integrableOn_isCompact hk).norm.const_mul B)
      hk.measurableSet
  have he (n : ℕ) (x : X) (y : Y) : ‖t x y * D.probe n (p y)‖ ≤ b y := by
    by_cases hy : y ∈ K
    · rw [norm_mul,show b y = _ from Set.indicator_of_mem hy _]
      exact mul_le_mul (hb x y) (D.probe_le n (p y)) (norm_nonneg _) ((norm_nonneg _).trans (hb x y))
    have hx : t x y = 0 := by by_contra hn; exact hy (hs x hn)
    simp [hx,b,hy]
  constructor
  · intro x
    refine tendsto_integral_of_dominated_convergence b (fun n =>
      ((ht x).mul ((D.probe n).continuous.comp p.continuous)).aestronglyMeasurable) hi
        (fun n => ae_of_all _ (he n x)) ?_
    filter_upwards [h.2] with y hy
    exact tendsto_const_nhds.congr' ((D.eventually_probe (p y) hy).mono fun n hn =>
      congrArg (t x y * ·) hn.symm)
  · exact ⟨∫ y, b y ∂μ,fun n x => norm_integral_le_of_norm_le hi (ae_of_all _ (he n x))⟩

theorem tendsto_test (h : D.Good μ p) (t : C_c(Y, ℂ)) :
    Tendsto (fun n => ∫ y, t y * D.probe n (p y) ∂μ) atTop (𝓝 (∫ y, t y * D.value (p y) ∂μ)) := by
  obtain ⟨B,hB⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn t.continuous.continuousOn
  refine (D.moments μ p h (fun _ : Unit => t) (fun _ => t.continuous)
    t.hasCompactSupport.isCompact (fun _ => subset_tsupport t) (B := max 0 B) ?_).1 ()
  intro _ y
  by_cases hy : t y = 0
  · rw [hy,norm_zero]; exact le_max_left _ _
  exact (hB y (subset_tsupport t hy)).trans (le_max_right _ _)

end Moments

open scoped CategoryTheory.MonObj
open KernelRank CentralDatum.Level LocalHeightProduct

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure] (g : L.Domain)
    (f : C_c(L.Domain, ℂ))
    (σ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))
    (v : L.V) (p : C(localKernel L v, Z))

theorem tests (h : D.Good (dy v) p) (hc : ∀ y, operatorTrace (atPlace g v y dy σ f) =
    ∫ z, f (vary g v y z) * D.value (p z) ∂dy v) :
    Tests dy g f σ v (fun n => (D.probe n).comp p) := by
  let t := restrictSlice (closed_translate L g) f
  have hk := t.hasCompactSupport.isCompact
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn t.continuous.continuousOn
  have hs (y : ∀ w, localKernel L w) : Function.support (fun z => f (vary g v y z)) ⊆
      (fun u : ∀ w, localKernel L w => u v) '' tsupport t := by
    intro z hz
    exact ⟨Function.update y v z,subset_tsupport t hz,Function.update_self ..⟩
  have hb (y : ∀ w, localKernel L w) (z : localKernel L v) : ‖f (vary g v y z)‖ ≤ max 0 B := by
    by_cases hz : f (vary g v y z) = 0
    · rw [hz,norm_zero]; exact le_max_left _ _
    exact (hB (Function.update y v z) (subset_tsupport t hz)).trans (le_max_right _ _)
  obtain ⟨hl,hm⟩ := D.moments (dy v) p h (fun y z => f (vary g v y z))
    (fun y => f.continuous.comp (closed_vary g v y).continuous) (hk.image (continuous_apply v)) hs hb
  refine ⟨fun y => ?_, hm⟩
  rw [hc y]
  exact hl y

end RegularDensity
end Langlands.Stabilization.Ordinary.Spectral.SliceLimits

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.RegularDensity.Good
