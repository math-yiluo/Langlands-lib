import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Langlands.Analysis.ComplexSubmoduleClosure

/-! # Weak integrals in complete locally convex complex spaces -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter

namespace Langlands.Analysis

section Definition

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- `v` is a weak integral of `f` against `μ`: every continuous complex-linear functional
`ℓ` makes `ℓ ∘ f` integrable, with integral `ℓ v`. -/
def HasWeakIntegral (μ : Measure X) (f : X → E) (v : E) : Prop :=
  ∀ ℓ : StrongDual ℂ E, Integrable (fun x => ℓ (f x)) μ ∧ ℓ v = ∫ x, ℓ (f x) ∂μ

open Classical in
/-- The weak integral of `f` against `μ`, and `0` when no weak integral exists. -/
def weakIntegral (μ : Measure X) (f : X → E) : E :=
  if h : ∃ v, HasWeakIntegral μ f v then h.choose else 0

variable {μ : Measure X} {f g : X → E} {v w : E}

theorem HasWeakIntegral.integrable (h : HasWeakIntegral μ f v) (ℓ : StrongDual ℂ E) :
    Integrable (fun x => ℓ (f x)) μ :=
  (h ℓ).1

theorem HasWeakIntegral.apply (h : HasWeakIntegral μ f v) (ℓ : StrongDual ℂ E) :
    ℓ v = ∫ x, ℓ (f x) ∂μ :=
  (h ℓ).2

theorem hasWeakIntegral_weakIntegral (h : ∃ v, HasWeakIntegral μ f v) :
    HasWeakIntegral μ f (weakIntegral μ f) := by
  unfold weakIntegral
  split_ifs
  exact h.choose_spec

theorem hasWeakIntegral_zero : HasWeakIntegral μ (fun _ => (0 : E)) 0 := by
  intro ℓ
  simp

theorem HasWeakIntegral.add (hf : HasWeakIntegral μ f v) (hg : HasWeakIntegral μ g w) :
    HasWeakIntegral μ (fun x => f x + g x) (v + w) := by
  intro ℓ
  simp only [map_add]
  exact ⟨(hf ℓ).1.add (hg ℓ).1, by rw [(hf ℓ).2, (hg ℓ).2, integral_add (hf ℓ).1 (hg ℓ).1]⟩

theorem HasWeakIntegral.const_smul (c : ℂ) (hf : HasWeakIntegral μ f v) :
    HasWeakIntegral μ (fun x => c • f x) (c • v) := by
  intro ℓ
  simp only [map_smul, smul_eq_mul]
  exact ⟨(hf ℓ).1.const_mul c, by rw [(hf ℓ).2, integral_const_mul]⟩

theorem HasWeakIntegral.neg (hf : HasWeakIntegral μ f v) :
    HasWeakIntegral μ (fun x => -f x) (-v) := by
  simpa using hf.const_smul (-1)

theorem HasWeakIntegral.sub (hf : HasWeakIntegral μ f v) (hg : HasWeakIntegral μ g w) :
    HasWeakIntegral μ (fun x => f x - g x) (v - w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasWeakIntegral.finset_sum {ι : Type*} (s : Finset ι) {F : ι → X → E} {V : ι → E}
    (h : ∀ i ∈ s, HasWeakIntegral μ (F i) (V i)) :
    HasWeakIntegral μ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasWeakIntegral_zero (μ := μ) (E := E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- If `φ` is integrable, then `x ↦ φ x • w` has weak integral `(∫ φ dμ) • w`. -/
theorem hasWeakIntegral_smul_const {φ : X → ℂ} (hφ : Integrable φ μ) (w : E) :
    HasWeakIntegral μ (fun x => φ x • w) ((∫ x, φ x ∂μ) • w) := by
  intro ℓ
  simp only [map_smul, smul_eq_mul]
  exact ⟨hφ.mul_const _, by rw [integral_mul_const]⟩

theorem HasWeakIntegral.congr_ae (hf : HasWeakIntegral μ f v) (hfg : f =ᵐ[μ] g) :
    HasWeakIntegral μ g v := by
  intro ℓ
  have hℓ : (fun x => ℓ (f x)) =ᵐ[μ] fun x => ℓ (g x) := hfg.mono fun x hx => congrArg ℓ hx
  exact ⟨(hf ℓ).1.congr hℓ, by rw [(hf ℓ).2, integral_congr_ae hℓ]⟩

/-- Continuous linear maps commute with weak integrals: if `v` is a weak integral of `f`, then
`T v` is a weak integral of `T ∘ f`. -/
theorem HasWeakIntegral.map {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (hf : HasWeakIntegral μ f v) (T : E →L[ℂ] F) :
    HasWeakIntegral μ (fun x => T (f x)) (T v) := by
  intro ℓ
  exact hf (ℓ.comp T)

end Definition

section LocallyConvex

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

variable {μ : Measure X} {f g : X → E} {v w : E}

/-- Weak integrals are unique in a Hausdorff locally convex space `E`. -/
theorem HasWeakIntegral.unique [T2Space E] (hv : HasWeakIntegral μ f v)
    (hw : HasWeakIntegral μ f w) : v = w := by
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hne
  rw [(hv ℓ).2, (hw ℓ).2] at hℓ
  exact lt_irrefl _ hℓ

theorem HasWeakIntegral.weakIntegral_eq [T2Space E] (h : HasWeakIntegral μ f v) :
    weakIntegral μ f = v :=
  (hasWeakIntegral_weakIntegral ⟨v, h⟩).unique h

/-- A weak integral of a function with values almost everywhere in a closed submodule lies in
that submodule. -/
theorem HasWeakIntegral.mem_of_ae_mem (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (h : HasWeakIntegral μ f v) (hfS : ∀ᵐ x ∂μ, f x ∈ S) : v ∈ S := by
  have hcl := mem_topologicalClosure_of_forall_complex_annihilator S v fun ℓ hℓ => by
    rw [(h ℓ).2]
    calc ∫ x, ℓ (f x) ∂μ = ∫ _x, (0 : ℂ) ∂μ :=
          integral_congr_ae (hfS.mono fun x hx => hℓ _ hx)
      _ = 0 := integral_zero _ _
  rwa [hS.submodule_topologicalClosure_eq] at hcl

/-- The closed convex hull of a compact set in a complete locally convex space is compact. -/
theorem isCompact_closedConvexHull [CompleteSpace E] {C : Set E} (hC : IsCompact C) :
    IsCompact (closedConvexHull ℝ C) := by
  have := IsScalarTower.continuousSMul (M := ℝ) (α := E) ℂ
  rw [closedConvexHull_eq_closure_convexHull]
  exact hC.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure

omit [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] in
/-- Let `ν` be a probability measure and `C ⊆ E` a set whose closed convex hull is compact. If
`f x ∈ C` for `ν`-almost every `x` and `ℓ ∘ f` is integrable for every continuous complex-linear
functional `ℓ`, then each finite set `u` of such functionals is matched by a point `y` of
`closedConvexHull ℝ C`: `ℓ y = ∫ ℓ ∘ f dν` for all `ℓ ∈ u`. -/
theorem exists_mem_closedConvexHull_forall_mem_finset_eq
    {ν : Measure X} [IsProbabilityMeasure ν] {C : Set E}
    (hK : IsCompact (closedConvexHull ℝ C)) (hfC : ∀ᵐ x ∂ν, f x ∈ C)
    (hf : ∀ ℓ : StrongDual ℂ E, Integrable (fun x => ℓ (f x)) ν)
    (u : Finset (StrongDual ℂ E)) :
    ∃ y ∈ closedConvexHull ℝ C, ∀ ℓ ∈ u, ℓ y = ∫ x, ℓ (f x) ∂ν := by
  classical
  have := IsScalarTower.continuousSMul (M := ℝ) (α := E) ℂ
  let L : E →ₗ[ℝ] (u → ℂ) :=
    LinearMap.pi fun ℓ => ((ℓ.1 : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ).restrictScalars ℝ
  have hL : ∀ y (ℓ : u), L y ℓ = ℓ.1 y := fun _ _ => rfl
  have hLc : Continuous L := continuous_pi fun ℓ => ℓ.1.continuous
  have hLK : IsCompact (L '' closedConvexHull ℝ C) := hK.image hLc
  have hconv : Convex ℝ (L '' closedConvexHull ℝ C) := convex_closedConvexHull.linear_image L
  have hint : ∀ ℓ : u, Integrable (fun x => L (f x) ℓ) ν := fun ℓ => hf ℓ.1
  obtain ⟨y, hyK, hy⟩ := hconv.integral_mem hLK.isClosed
    (hfC.mono fun x hx => ⟨f x, subset_closedConvexHull hx, rfl⟩)
    (integrable_pi_iff.2 hint)
  refine ⟨y, hyK, fun ℓ hℓ => ?_⟩
  have h1 := congrFun hy ⟨ℓ, hℓ⟩
  rw [eval_integral hint] at h1
  simpa only [hL] using h1

omit [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] in
/-- Existence of weak integrals for finite measures in a Hausdorff space `E`: if `C ⊆ E` has
compact closed convex hull, `f x ∈ C` for `ν`-almost every `x`, and `ℓ ∘ f` is integrable for
every continuous complex-linear functional `ℓ`, then `f` has a weak integral with respect to
`ν`. -/
theorem exists_hasWeakIntegral_of_isCompact_closedConvexHull [T2Space E]
    {ν : Measure X} [IsFiniteMeasure ν] {C : Set E}
    (hK : IsCompact (closedConvexHull ℝ C)) (hfC : ∀ᵐ x ∂ν, f x ∈ C)
    (hf : ∀ ℓ : StrongDual ℂ E, Integrable (fun x => ℓ (f x)) ν) :
    ∃ v, HasWeakIntegral ν f v := by
  rcases eq_zero_or_neZero ν with hν | hν
  · subst hν
    exact ⟨0, fun ℓ => ⟨hf ℓ, by simp⟩⟩
  set c : ENNReal := ν univ with hc
  have hc0 : c ≠ 0 := by simpa [hc] using hν.out
  have hctop : c ≠ ⊤ := measure_ne_top ν univ
  set ν' : Measure X := c⁻¹ • ν with hν'
  have hprob : IsProbabilityMeasure ν' := by rw [hν', hc]; infer_instance
  have hf' : ∀ ℓ : StrongDual ℂ E, Integrable (fun x => ℓ (f x)) ν' := fun ℓ =>
    (hf ℓ).smul_measure (ENNReal.inv_ne_top.2 hc0)
  have hfC' : ∀ᵐ x ∂ν', f x ∈ C := Measure.ae_smul_measure hfC _
  obtain ⟨y, hy⟩ := hK.inter_iInter_nonempty
    (fun ℓ : StrongDual ℂ E => {y : E | ℓ y = ∫ x, ℓ (f x) ∂ν'})
    (fun ℓ => isClosed_eq ℓ.continuous continuous_const)
    (fun u => by
      obtain ⟨y, hyK, hy⟩ := exists_mem_closedConvexHull_forall_mem_finset_eq hK hfC' hf' u
      exact ⟨y, hyK, mem_iInter₂.2 fun ℓ hℓ => hy ℓ hℓ⟩)
  have hy' : ∀ ℓ : StrongDual ℂ E, ℓ y = ∫ x, ℓ (f x) ∂ν' := fun ℓ =>
    (mem_iInter.1 hy.2) ℓ
  refine ⟨(c.toReal : ℂ) • y, fun ℓ => ⟨hf ℓ, ?_⟩⟩
  have hcr : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hctop⟩
  rw [map_smul, hy', hν', integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hcr),
    one_mul]

/-- Let `E` be complete and Hausdorff, let the open sets of `X` be measurable, and let `μ` be
finite on compact sets. Then every continuous compactly supported `f : X → E` has a weak integral
with respect to `μ`. -/
theorem exists_hasWeakIntegral_of_continuous_hasCompactSupport [T2Space E] [CompleteSpace E]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) (hfs : HasCompactSupport f) :
    ∃ v, HasWeakIntegral μ f v := by
  have hfin : IsFiniteMeasure (μ.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.2 (hfs.isCompact.measure_lt_top).ne
  have hint : ∀ ℓ : StrongDual ℂ E, Integrable (fun x => ℓ (f x)) μ := fun ℓ =>
    (ℓ.continuous.comp hf).integrable_of_hasCompactSupport (hfs.comp_left (map_zero ℓ))
  obtain ⟨v, hv⟩ := exists_hasWeakIntegral_of_isCompact_closedConvexHull
    (ν := μ.restrict (tsupport f)) (C := range f)
    (isCompact_closedConvexHull (hfs.isCompact_range hf))
    (Eventually.of_forall fun x => mem_range_self x) fun ℓ => (hint ℓ).restrict
  refine ⟨v, fun ℓ => ⟨hint ℓ, ?_⟩⟩
  rw [(hv ℓ).2]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

theorem hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport [T2Space E]
    [CompleteSpace E] [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) (hfs : HasCompactSupport f) :
    HasWeakIntegral μ f (weakIntegral μ f) :=
  hasWeakIntegral_weakIntegral (exists_hasWeakIntegral_of_continuous_hasCompactSupport hf hfs)

/-- If `v` is a weak integral of `f`, `p` is a continuous real seminorm and `x ↦ p (f x)` is
integrable, then `p v ≤ ∫ p ∘ f dμ`. -/
theorem HasWeakIntegral.seminorm_le (p : Seminorm ℝ E) (hp : Continuous p)
    (h : HasWeakIntegral μ f v) (hpi : Integrable (fun x => p (f x)) μ) :
    p v ≤ ∫ x, p (f x) ∂μ := by
  have := IsScalarTower.continuousSMul (M := ℝ) (α := E) ℂ
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hr0 : 0 < r :=
    lt_of_le_of_lt (integral_nonneg fun x => apply_nonneg p (f x)) hr1
  have hclosed : IsClosed (p.closedBall 0 r) := by
    rw [Seminorm.closedBall_zero_eq]
    exact isClosed_le hp continuous_const
  have hv : v ∉ p.closedBall 0 r := by
    rw [Seminorm.mem_closedBall_zero]
    exact not_le.2 hr2
  obtain ⟨ℓ, u, hball, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (p.convex_closedBall 0 r) hclosed hv
  have hsmul : ∀ (t : ℝ) (y : E), RCLike.re (ℓ (t • y)) = t * RCLike.re (ℓ y) := fun t y => by
    rw [ℓ.map_smul_of_tower]
    simp
  have hu0 : 0 < u := by
    simpa using hball 0 (by simp [hr0.le])
  have hbound : ∀ y, RCLike.re (ℓ y) ≤ u / r * p y := by
    intro y
    rcases eq_or_lt_of_le (apply_nonneg p y) with hy | hy
    · rw [← hy, mul_zero]
      by_contra hpos
      push Not at hpos
      have hmem : ((u + 1) / RCLike.re (ℓ y)) • y ∈ p.closedBall 0 r := by
        rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, ← hy, mul_zero]
        exact hr0.le
      have h1 := hball _ hmem
      rw [hsmul, div_mul_cancel₀ _ hpos.ne'] at h1
      linarith
    · have hmem : (r / p y) • y ∈ p.closedBall 0 r := by
        rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr0 hy), div_mul_cancel₀ _ hy.ne']
      have h1 := hball _ hmem
      rw [hsmul] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      have h2 : r * RCLike.re (ℓ y) < u * p y := by
        have := mul_lt_mul_of_pos_right h1 hy
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hy.ne'] at this
      linarith
  have hre : RCLike.re (ℓ v) = ∫ x, RCLike.re (ℓ (f x)) ∂μ := by
    rw [(h ℓ).2]
    exact (integral_re (h ℓ).1).symm
  have hle : ∫ x, RCLike.re (ℓ (f x)) ∂μ ≤ ∫ x, u / r * p (f x) ∂μ :=
    integral_mono (h ℓ).1.re (hpi.const_mul _) fun x => hbound (f x)
  rw [integral_const_mul] at hle
  have hlt' : u / r * ∫ x, p (f x) ∂μ < u := by
    calc u / r * ∫ x, p (f x) ∂μ < u / r * r := mul_lt_mul_of_pos_left hr1 (div_pos hu0 hr0)
      _ = u := div_mul_cancel₀ _ hr0.ne'
  linarith

/-- Every neighbourhood of zero contains the open unit ball of a continuous real seminorm. -/
theorem exists_continuous_seminorm_ball_subset {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ p : Seminorm ℝ E, Continuous p ∧ ∀ y, p y < 1 → y ∈ U := by
  have := IsScalarTower.continuousSMul (M := ℝ) (α := E) ℂ
  obtain ⟨s, hs, hsU⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.1 hU
  let S : AbsConvexOpenSets ℝ E := ⟨s, hs⟩
  refine ⟨gaugeSeminormFamily ℝ E S, with_gaugeSeminormFamily.continuous_seminorm S,
    fun y hy => hsU ?_⟩
  have hball : y ∈ (gaugeSeminormFamily ℝ E S).ball 0 1 := by
    rwa [Seminorm.mem_ball_zero]
  rwa [gaugeSeminormFamily_ball] at hball

/-- Convergence in a locally convex space is tested by continuous real seminorms. -/
theorem tendsto_nhds_iff_seminorm {ι : Type*} {l : Filter ι} {u : ι → E} {y : E} :
    Tendsto u l (𝓝 y) ↔
      ∀ p : Seminorm ℝ E, Continuous p → ∀ ε > 0, ∀ᶠ i in l, p (u i - y) < ε := by
  constructor
  · intro h p hp ε hε
    have hc : Tendsto (fun i => p (u i - y)) l (𝓝 (p (y - y))) :=
      (hp.tendsto _).comp (h.sub tendsto_const_nhds)
    rw [sub_self, map_zero] at hc
    exact hc.eventually (gt_mem_nhds hε)
  · intro h
    rw [← tendsto_sub_nhds_zero_iff]
    intro U hU
    obtain ⟨p, hp, hpU⟩ := exists_continuous_seminorm_ball_subset hU
    exact (h p hp 1 one_pos).mono fun i hi => hpU _ hi

omit [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] in
/-- A real seminorm controls complex multiples through the real seminorm
`y ↦ p y + p (I • y)`. -/
theorem seminorm_complex_smul_le (p : Seminorm ℝ E) (z : ℂ) (y : E) :
    p (z • y) ≤ ‖z‖ * (p y + p (Complex.I • y)) := by
  have hz : z • y = z.re • y + z.im • (Complex.I • y) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      ← add_smul]
    congr 1
    simpa [mul_comm] using (Complex.re_add_im z).symm
  rw [hz]
  calc p (z.re • y + z.im • (Complex.I • y)) ≤ p (z.re • y) + p (z.im • (Complex.I • y)) :=
        map_add_le_add p _ _
    _ = |z.re| * p y + |z.im| * p (Complex.I • y) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖z‖ * p y + ‖z‖ * p (Complex.I • y) := by
        gcongr
        · exact Complex.abs_re_le_norm z
        · exact Complex.abs_im_le_norm z
    _ = ‖z‖ * (p y + p (Complex.I • y)) := by ring

omit [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] in
/-- The seminorm `y ↦ p y + p (I • y)` is continuous with `p`. -/
theorem continuous_seminorm_add_I (p : Seminorm ℝ E) (hp : Continuous p) :
    Continuous fun y : E => p y + p (Complex.I • y) :=
  hp.add (hp.comp (continuous_const_smul Complex.I))

/-- Let `E` be complete and Hausdorff, `X` Hausdorff with measurable open sets, and `μ` finite on
compact sets. If `(y, x) ↦ F y x` is jointly continuous and every `F y` vanishes outside a fixed
compact set `C`, then `y ↦ weakIntegral μ (F y)` is continuous. -/
theorem continuous_weakIntegral_of_continuous_uncurry [T2Space E] [CompleteSpace E]
    {Y : Type*} [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {F : Y → X → E} {C : Set X}
    (hC : IsCompact C) (hFC : ∀ y, ∀ x ∉ C, F y x = 0)
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun y => weakIntegral μ (F y) := by
  have hFy : ∀ y, Continuous (F y) := fun y =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hI : ∀ y, HasWeakIntegral μ (F y) (weakIntegral μ (F y)) := fun y =>
    hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport (hFy y)
      (HasCompactSupport.intro hC (hFC y))
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, tendsto_nhds_iff_seminorm]
  intro p hp ε hε
  set M := μ.real C with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hδ : 0 < ε / (M + 1) := div_pos hε (by linarith)
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ C, p (F y x - F y₀ x) < ε / (M + 1) := by
    refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : Y × X => p (F z.1 z.2 - F y₀ z.2) :=
      hp.comp (hF.sub ((hFy y₀).comp continuous_snd))
    have h0 : p (F y₀ x - F y₀ x) < ε / (M + 1) := by simpa using hδ
    exact (hc.tendsto (y₀, x)).eventually (gt_mem_nhds h0)
  filter_upwards [hev] with y hy
  have hg : Continuous fun x => p (F y x - F y₀ x) := hp.comp ((hFy y).sub (hFy y₀))
  have hgC : ∀ x ∉ C, p (F y x - F y₀ x) = 0 := fun x hx => by
    rw [hFC y x hx, hFC y₀ x hx, sub_self, map_zero]
  have hint : Integrable (fun x => p (F y x - F y₀ x)) μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hC hgC)
  have hle : ∀ x, p (F y x - F y₀ x) ≤ ε / (M + 1) := fun x => by
    by_cases hx : x ∈ C
    · exact (hy x hx).le
    · rw [hgC x hx]
      exact hδ.le
  calc p (weakIntegral μ (F y) - weakIntegral μ (F y₀))
      ≤ ∫ x, p (F y x - F y₀ x) ∂μ := ((hI y).sub (hI y₀)).seminorm_le p hp hint
    _ = ∫ x in C, p (F y x - F y₀ x) ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hgC).symm
    _ ≤ ∫ _x in C, ε / (M + 1) ∂μ :=
        setIntegral_mono hint.integrableOn
          (integrableOn_const hC.measure_lt_top.ne) hle
    _ = M * (ε / (M + 1)) := by rw [setIntegral_const, smul_eq_mul]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end LocallyConvex

end Langlands.Analysis
