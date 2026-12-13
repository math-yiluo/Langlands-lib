import Langlands.Representation.RealReductive.SchwartzCompactApproximationStatement
import Langlands.Representation.RealReductive.CartanLengthTranslation
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compact approximation by dilating an ambient bump -/

noncomputable section

set_option autoImplicit false
open Filter Topology Langlands.LinearLieGroup Langlands.HarishChandraSchwartz NormedSpace
open scoped ContDiff ENNReal

namespace Langlands.RealReductive
open RealReductiveGroup
universe u v

namespace SchwartzCutoff

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

section Profile
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The factor left in the error, or one of its derivatives. -/
private def Profile (F : E → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ x, ‖x‖ < 1 → F x = 0) ∧ ∃ c, ∀ x, 2 < ‖x‖ → F x = c

omit [FiniteDimensional ℝ E] in
private theorem Profile.diff {F : E → ℂ} (h : Profile F) {V : E → E} (hv : ContDiff ℝ ∞ V) :
    Profile (fun x => fderiv ℝ F x (V x)) := by
  obtain ⟨hs, hz, c, hc⟩ := h
  refine ⟨(contDiff_infty_iff_fderiv.mp hs).2.clm_apply hv, ?_, 0, ?_⟩
  · intro x hx
    have he : F =ᶠ[𝓝 x] fun _ => 0 := (continuous_norm.continuousAt.eventually
      (gt_mem_nhds hx)).mono hz
    change fderiv ℝ F x (V x) = 0
    rw [he.fderiv_eq, fderiv_const_apply, zero_apply]
  · intro x hx
    have he : F =ᶠ[𝓝 x] fun _ => c := (continuous_norm.continuousAt.eventually
      (lt_mem_nhds hx)).mono hc
    change fderiv ℝ F x (V x) = 0
    rw [he.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem Profile.bound {F : E → ℂ} (h : Profile F) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x, ‖F x‖ₑ ≤ B := by
  obtain ⟨hs, _, c, hc⟩ := h
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : E) 2).bddAbove_image hs.continuous.norm.continuousOn
  refine ⟨ENNReal.ofReal (max b ‖c‖), ENNReal.ofReal_lt_top, fun x => ?_⟩
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact (hb ⟨x, by simpa using hx, rfl⟩).trans (le_max_left _ _)
  · rw [hc x hx]; exact le_max_right _ _

private theorem exists_profile (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ F : E → ℂ, Profile F ∧ ∀ x, 2 < ‖x‖ → F x = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let F : E → ℂ := fun x => 1 - (b x : ℂ)
  have he (x : E) (hx : 2 < ‖x‖) : F x = 1 := by
    have hx' : x ∉ tsupport b := by rw [b.tsupport_eq]; simpa [b] using hx
    simp [F, image_eq_zero_of_notMem_tsupport hx']
  refine ⟨F, ⟨contDiff_const.sub (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_, 1, he⟩, he⟩
  intro x hx
  have hx' : x ∈ Metric.closedBall (0 : E) b.rIn := by simpa [b] using hx.le
  simp [F, b.one_of_mem_closedBall hx']
end Profile

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private def pair (g : R.zeroGroup) : A × A :=
  (↑(R.toUnits (g : G)), ↑(R.toUnits (g : G))⁻¹)

private theorem closed_pair : IsClosedEmbedding (pair R) := by
  let e : A × Aᵐᵒᵖ ≃ₜ A × A := (Homeomorph.refl A).prodCongr MulOpposite.opHomeomorph.symm
  exact e.isClosedEmbedding.comp (Units.isClosedEmbedding_embedProduct.comp
    (R.isClosedEmbedding.comp R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal))

private def scaled (a : ℝ) (g : R.zeroGroup) : A × A := a • pair R g

private theorem exists_scale (n : ℕ) : ∃ a : ℝ, a ≠ 0 ∧
    ∀ g : R.zeroGroup, R.cartanLength g ≤ n → ‖scaled R a g‖ < 1 := by
  have hK := R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
    (R.isCompact_cartanLength_sublevel n)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (closed_pair R).continuous.norm.continuousOn
  have hp : 0 < |B| + 1 := by positivity
  refine ⟨(|B| + 1)⁻¹, (inv_pos.mpr hp).ne', fun g hg => ?_⟩
  have hbg : ‖pair R g‖ ≤ B := hB ⟨g, hg, rfl⟩
  rw [scaled, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp, mul_one]
  linarith [le_abs_self B]

private theorem units_exp (X : R.zeroGroupLieAlgebra) :
    R.toUnits (R.zeroGroupExp X : G) = expUnit A (X : A) :=
  congrArg Subtype.val (zeroRangeEquiv_zeroGroupExp R X)

private theorem scaled_left (g : R.zeroGroup) (a : ℝ) (X : R.zeroGroupLieAlgebra) :
    scaled R a (g * R.zeroGroupExp X) =
      ((scaled R a g).1 * exp (X : A), exp (-(X : A)) * (scaled R a g).2) := by
  simp only [scaled, pair, Subgroup.coe_mul, map_mul, units_exp, Units.val_mul, mul_inv_rev,
    coe_expUnit, coe_expUnit_inv, Prod.smul_mk, smul_mul_assoc, mul_smul_comm]

private theorem scaled_right (g : R.zeroGroup) (a : ℝ) (X : R.zeroGroupLieAlgebra) :
    scaled R a (R.zeroGroupExp X * g) =
      (exp (X : A) * (scaled R a g).1, (scaled R a g).2 * exp (-(X : A))) := by
  simp only [scaled, pair, Subgroup.coe_mul, map_mul, units_exp, Units.val_mul, mul_inv_rev,
    coe_expUnit, coe_expUnit_inv, Prod.smul_mk, smul_mul_assoc, mul_smul_comm]

private def factor (a : ℝ) (F : A × A → ℂ) : R.zeroGroup → ℂ := F ∘ scaled R a

private theorem smooth_factor (a : ℝ) {F : A × A → ℂ} (h : Profile F) :
    R.IsSmoothOnZeroGroup (factor R a F) := by
  intro g
  simp only [factor, Function.comp_apply, scaled_left]
  have he : ContDiff ℝ ∞ (exp : A → A) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x
  have hx := R.zeroGroupLieAlgebra.subtypeL.contDiff (n := ∞)
  exact (h.1.comp ((contDiff_const.mul (he.comp hx)).prodMk
    ((he.comp hx.neg).mul contDiff_const))).contDiffAt

private theorem exp_line (x : A) : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0

private theorem left_factor (X : R.zeroGroupLieAlgebra) {F : A × A → ℂ} (h : Profile F) :
    ∃ H, Profile H ∧ ∀ a, R.leftInvariantDerivative X (factor R a F) = factor R a H := by
  let V : A × A → A × A := fun p => (p.1 * (X : A), (-(X : A)) * p.2)
  have hv : ContDiff ℝ ∞ V := (contDiff_fst.mul contDiff_const).prodMk
    (contDiff_const.mul contDiff_snd)
  refine ⟨_, h.diff hv, fun a => ?_⟩
  funext g
  let p := scaled R a g
  have hd := ((exp_line (X : A)).const_mul p.1).prodMk ((exp_line (-(X : A))).mul_const p.2)
  have hf := (h.1.differentiable (by simp) p).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hd (by simp)
  simpa only [leftInvariantDerivative, factor, Function.comp_apply, scaled_left,
    Submodule.coe_smul_of_tower, smul_neg, p, V, Function.comp_def] using hcomp.deriv

private theorem right_factor (X : R.zeroGroupLieAlgebra) {F : A × A → ℂ} (h : Profile F) :
    ∃ H, Profile H ∧ ∀ a, R.rightInvariantDerivative X (factor R a F) = factor R a H := by
  let V : A × A → A × A := fun p => ((X : A) * p.1, p.2 * (-(X : A)))
  have hv : ContDiff ℝ ∞ V := (contDiff_const.mul contDiff_fst).prodMk
    (contDiff_snd.mul contDiff_const)
  refine ⟨_, h.diff hv, fun a => ?_⟩
  funext g
  let p := scaled R a g
  have hd := ((exp_line (X : A)).mul_const p.1).prodMk ((exp_line (-(X : A))).const_mul p.2)
  have hf := (h.1.differentiable (by simp) p).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hd (by simp)
  simpa only [rightInvariantDerivative, factor, Function.comp_apply, scaled_right,
    Submodule.coe_smul_of_tower, smul_neg, p, V, Function.comp_def] using hcomp.deriv

private theorem left_curve {f : R.zeroGroup → ℂ} (h : R.IsSmoothOnZeroGroup f)
    (X : R.zeroGroupLieAlgebra) (g : R.zeroGroup) :
    DifferentiableAt ℝ (fun t : ℝ => f (g * R.zeroGroupExp (t • X))) 0 := by
  have hc : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  exact (((h g).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc
    (by simp)).differentiableAt

private theorem left_mul {f k : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f)
    (hk : R.IsSmoothOnZeroGroup k) (X : R.zeroGroupLieAlgebra) :
    R.leftInvariantDerivative X (f * k) = R.leftInvariantDerivative X f * k +
      f * R.leftInvariantDerivative X k := by
  have he : R.zeroGroupExp (0 : R.zeroGroupLieAlgebra) = 1 := by
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    simp [units_exp]
  funext g
  simpa only [leftInvariantDerivative, Pi.mul_apply, Pi.add_apply, zero_smul, he, mul_one] using
    deriv_fun_mul (left_curve R hf X g) (left_curve R hk X g)

private theorem right_mul {f k : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f)
    (hk : R.IsSmoothOnZeroGroup k) (X : R.zeroGroupLieAlgebra) :
    R.rightInvariantDerivative X (f * k) = R.rightInvariantDerivative X f * k +
      f * R.rightInvariantDerivative X k := by
  funext g
  simp only [Pi.mul_apply, Pi.add_apply, rightInvariantDerivative_eq_left]
  exact congrFun (left_mul R hf hk (R.zeroAd g⁻¹ X)) g

open private schwartzDerivativeSeminorm_add_le from Langlands.Representation.RealReductive.Schwartz

private def Decays (u : ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ, u n ≤ ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * C

private theorem Decays.finite {u : ℕ → ℝ≥0∞} (h : Decays u) (n : ℕ) : u n < ⊤ := by
  obtain ⟨C, hC, hu⟩ := h
  exact (hu n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)

private theorem Decays.limit {u : ℕ → ℝ≥0∞} (h : Decays u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨C, hC, hu⟩ := h
  have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  have hz := ENNReal.Tendsto.mul_const (b := C)
    (ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ht)) (Or.inr hC.ne)
  rw [ENNReal.ofReal_zero, zero_mul] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le) hu

variable {R}

private theorem decay_sum (d : R.IwasawaCoordinates) (l r : List R.zeroGroupLieAlgebra) (s : ℝ)
    {f k : ℕ → R.zeroGroup → ℂ} (hf : ∀ n, R.IsSmoothOnZeroGroup (f n))
    (hk : ∀ n, R.IsSmoothOnZeroGroup (k n))
    (u : Decays fun n => schwartzDerivativeSeminorm d l r s (f n))
    (v : Decays fun n => schwartzDerivativeSeminorm d l r s (k n)) :
    Decays fun n => schwartzDerivativeSeminorm d l r s (f n + k n) := by
  obtain ⟨C, hC, hu⟩ := u
  obtain ⟨D, hD, hv⟩ := v
  refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun n => ?_⟩
  rw [mul_add]
  exact (schwartzDerivativeSeminorm_add_le d l r s (hf n) (hk n)).trans (add_le_add (hu n) (hv n))

private theorem weight_shift {T : Type*} (Ξ σ : T → ℝ) (s : ℝ) (x : T) (n : ℕ)
    (hx : (n : ℝ) < σ x) : weight Ξ σ s x ≤
      ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * weight Ξ σ (s + 1) x := by
  have hp : 0 < 1 + σ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : 0 < 1 + (n : ℝ) := by positivity
  have he : weight Ξ σ (s + 1) x = ENNReal.ofReal (1 + σ x) * weight Ξ σ s x := by
    unfold weight
    rw [Real.rpow_add hp, Real.rpow_one, ← ENNReal.ofReal_mul hp.le]
    congr 1
    ring
  rw [he, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hn).le]
  apply le_mul_of_one_le_left'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hn).mpr (by linarith))

variable (d : R.IwasawaCoordinates) (a : ℕ → ℝ)
  (ha : ∀ (n : ℕ) (g : R.zeroGroup), R.cartanLength g ≤ n → ‖scaled R (a n) g‖ < 1)

include ha in
private theorem decay_base (s : ℝ) {k : R.zeroGroup → ℂ}
    (hk : schwartzDerivativeSeminorm d [] [] (s + 1) k < ⊤)
    {F : A × A → ℂ} (h : Profile F) :
    Decays fun n => schwartzDerivativeSeminorm d [] [] s (factor R (a n) F * k) := by
  obtain ⟨B, hB, hbound⟩ := h.bound
  refine ⟨B * schwartzDerivativeSeminorm d [] [] (s + 1) k, ENNReal.mul_lt_top hB hk, fun n => ?_⟩
  let Ξ : R.zeroGroup → ℝ := fun g => sphericalXi d g
  let σ : R.zeroGroup → ℝ := fun g => R.cartanLength g
  change nu Ξ σ s (factor R (a n) F * k) ≤
    ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * (B * nu Ξ σ (s + 1) k)
  refine iSup_le fun g => ?_
  rw [Pi.mul_apply, factor, Function.comp_apply, enorm_mul]
  rcases le_or_gt (σ g) (n : ℝ) with hg | hg
  · rw [h.2.1 _ (ha n g hg), enorm_zero, zero_mul, zero_mul]; exact bot_le
  calc
    _ ≤ B * ‖k g‖ₑ * (ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * weight Ξ σ (s + 1) g) :=
      mul_le_mul' (mul_le_mul' (hbound _) le_rfl) (weight_shift Ξ σ s g n hg)
    _ = ENNReal.ofReal ((1 + (n : ℝ))⁻¹) * (B * (‖k g‖ₑ * weight Ξ σ (s + 1) g)) := by ac_rfl
    _ ≤ _ := by gcongr; exact enorm_mul_weight_le_nu k g

private theorem smooth_product {k : R.zeroGroup → ℂ} (hk : R.IsSmoothOnZeroGroup k)
    {F : A × A → ℂ} (h : Profile F) (b : ℝ) :
    R.IsSmoothOnZeroGroup (factor R b F * k) :=
  fun g => (smooth_factor R b h g).mul (hk g)

include ha in
private theorem decay_left (s : ℝ) (l : List R.zeroGroupLieAlgebra)
    {k : R.zeroGroup → ℂ} (hk : R.IsSmoothOnZeroGroup k)
    (hb : ∀ L, schwartzDerivativeSeminorm d L [] (s + 1) k < ⊤)
    {F : A × A → ℂ} (h : Profile F) :
    Decays fun n => schwartzDerivativeSeminorm d l [] s (factor R (a n) F * k) := by
  induction l using List.reverseRecOn generalizing k F with
  | nil => exact decay_base d a ha s (hb []) h
  | append_singleton l X ih =>
    obtain ⟨H, hH, he⟩ := left_factor R X h
    have hb' (L) : schwartzDerivativeSeminorm d L [] (s + 1) (R.leftInvariantDerivative X k) < ⊤ := by
      simpa only [schwartzDerivativeSeminorm, mixedInvariantDerivative, List.foldr_append,
        List.foldr_cons, List.foldr_nil] using hb (L ++ [X])
    have hk' := hk.leftInvariantDerivative R X
    have ht := decay_sum d l [] s (fun n => smooth_product hk hH (a n))
      (fun n => smooth_product hk' h (a n)) (ih hk hb hH) (ih hk' hb' h)
    simpa only [schwartzDerivativeSeminorm, mixedInvariantDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil, left_mul R (smooth_factor R _ h) hk, he] using ht

include ha in
private theorem decay_mixed (s : ℝ) (l r : List R.zeroGroupLieAlgebra)
    {k : R.zeroGroup → ℂ} (hk : schwartzSpace d k) {F : A × A → ℂ} (h : Profile F) :
    Decays fun n => schwartzDerivativeSeminorm d l r s (factor R (a n) F * k) := by
  induction r using List.reverseRecOn generalizing k F with
  | nil =>
    apply decay_left d a ha s l hk.1 _ h
    intro L
    exact (nu_mono (fun g : R.zeroGroup => R.cartanLength_nonneg g)
      (le_max_left (s + 1) 0) _).trans_lt (hk.2 L [] _ (le_max_right _ _))
  | append_singleton r X ih =>
    obtain ⟨H, hH, he⟩ := right_factor R X h
    have hk' : schwartzSpace d (R.rightInvariantDerivative X k) := by
      refine ⟨hk.1.rightInvariantDerivative R X, fun L M t ht => ?_⟩
      simpa only [schwartzDerivativeSeminorm, mixedInvariantDerivative, List.foldr_append,
        List.foldr_cons, List.foldr_nil] using hk.2 L (M ++ [X]) t ht
    have ht := decay_sum d l r s (fun n => smooth_product hk.1 hH (a n))
      (fun n => smooth_product hk'.1 h (a n)) (ih hk hH) (ih hk' h)
    simpa only [schwartzDerivativeSeminorm, mixedInvariantDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil, right_mul R (smooth_factor R _ h) hk.1, he] using ht

end SchwartzCutoff

open SchwartzCutoff
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- A single sequence of smooth compact truncations approximates a Schwartz function
in every mixed Harish-Chandra seminorm. -/
theorem schwartzCompactApproximation : SchwartzCompactApproximationStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R _ d f hf
  let := R.t2Space
  choose a ha0 ha using exists_scale R
  obtain ⟨F, hF, h1⟩ := exists_profile (A × A)
  let err := fun n => factor R (a n) F * f
  have hdec (l r : List R.zeroGroupLieAlgebra) (s : ℝ) :
      Decays fun n => schwartzDerivativeSeminorm d l r s (err n) :=
    decay_mixed d a ha s l r hf hF
  refine ⟨fun n => f - err n, fun n => ⟨?_, ?_⟩, fun l r s => ?_⟩
  · have herr : schwartzSpace d (err n) :=
      ⟨smooth_product hf.1 hF _, fun l r s _ => (hdec l r s).finite n⟩
    exact (schwartzSubmodule d).sub_mem hf herr
  · have he : IsClosedEmbedding (scaled R (a n)) :=
      (Homeomorph.smulOfNeZero (a n) (ha0 n)).isClosedEmbedding.comp (closed_pair R)
    refine HasCompactSupport.intro (he.isCompact_preimage (isCompact_closedBall (0 : A × A) 2))
      fun g hg => ?_
    have hg' : 2 < ‖scaled R (a n) g‖ := by simpa using hg
    simp only [Pi.sub_apply, err, Pi.mul_apply, factor, Function.comp_apply, h1 _ hg', one_mul,
      sub_self]
  · simp only [sub_sub_cancel]
    exact (hdec l r s).limit

end Langlands.RealReductive
