import Langlands.Representation.Archimedean.BGChaseReps
import Langlands.Global.LeftCosetSpace
import Langlands.Representation.Unitary.Basic
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The differential of right translation on smooth functions of the norm-one quotient

Let `Δ` be a subgroup of the norm-one group `G¹` with compact quotient `Δ \ G¹`, and let `π`
be a Lie algebra action on the smooth functions that differentiates right translation along
tangent curves (`IsHarrisUnitarySmoothQuotientDifferential`). This file shows that `π` is
the derivative of right translation in the square mean, that it is covariant for the adjoint
action, and that every subspace of compact-finite smooth functions stable under both actions
is a `(𝔤, K)`-module; inside a square-integrable realization it is unitarizable. See
`HarrisUnitarySmoothDifferential.md`. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Operator ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "Kc" => harrisUnitaryCompact n I d

/-! ## One-parameter subgroups of the real form -/

/-- A vector of the real form lies in the exponential Lie model. -/
theorem harrisUnitaryRealForm_mem_lieModel {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d) :
    X.matrices ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) :=
  mem_harrisUnitaryLieModel_iff.mpr (eq_neg_of_add_eq_zero_right hX)

/-- The one-parameter subgroup `t ↦ exp(t X)` of the norm-one group through a vector `X`
of the real form. -/
def harrisUnitaryRealCurve (X : 𝔤¹) (hX : X ∈ harrisUnitaryRealForm n I d) (t : ℝ) : G¹ :=
  harrisUnitaryExp n I d (t • ⟨X.matrices, harrisUnitaryRealForm_mem_lieModel hX⟩)

/-- The one-parameter subgroup of `X` is a tangent curve with tangent vector `X`. -/
theorem isHarrisUnitaryTangent_realCurve {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d) :
    IsHarrisUnitaryTangent (harrisUnitaryRealCurve X hX) X :=
  isHarrisUnitaryTangent_exp _

/-- The one-parameter law `exp((s + t) X) = exp(s X) exp(t X)`. -/
theorem harrisUnitaryRealCurve_add {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d) (s t : ℝ) :
    harrisUnitaryRealCurve X hX (s + t) =
      harrisUnitaryRealCurve X hX s * harrisUnitaryRealCurve X hX t :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup n I d)).expG_add_smul _ s t

@[simp]
theorem harrisUnitaryRealCurve_zero {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d) :
    harrisUnitaryRealCurve X hX 0 = 1 := by
  rw [harrisUnitaryRealCurve, zero_smul]
  exact harrisUnitaryExp_zero

/-- The one-parameter subgroup is continuous. -/
theorem continuous_harrisUnitaryRealCurve {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d) :
    Continuous (harrisUnitaryRealCurve X hX) :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup n I d)).continuous_expG.comp
    (continuous_id.smul continuous_const)

/-- Conjugating a tangent curve by `g` applies the adjoint action of `g` to its tangent
vector. -/
theorem IsHarrisUnitaryTangent.conj {γ : ℝ → G¹} {X : 𝔤¹} (hγ : IsHarrisUnitaryTangent γ X)
    (g : G¹) :
    IsHarrisUnitaryTangent (fun t => g * γ t * g⁻¹) (HarrisUnitaryGroup.adjoint n I d g X) := by
  refine ⟨by
    show g * γ 0 * g⁻¹ = 1
    rw [hγ.1, mul_one, mul_inv_cancel], fun i a b => ?_⟩
  let u : M := ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : M)
  let v : M := (((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹ : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : M)
  have hd : HasDerivAt (fun t => u * harrisUnitaryMatrix (γ t) * v) (u * X.matrices * v) 0 :=
    (hγ.hasDerivAt_matrix.const_mul u).mul_const v
  let L : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ LinearMap.proj i)
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

/-! ## Right translation along one-parameter subgroups -/

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R" => harrisUnitarySmoothRightAction n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ

local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {Δ}

/-- The exponential-chart smooth functions on the left quotient are continuous: near each
point `x` of the group, `z ↦ f([z])` is the composite of a chart-smooth function with the
inverse of the translated exponential chart. -/
private theorem continuous_smoothQuotient_val (f : S∞) : Continuous f.val := by
  apply (Langlands.Global.LeftCosetSpace.continuous_iff Δ).2
  apply continuous_iff_continuousAt.mpr
  intro x
  let h := isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
  let e := (h.chart (1 : G¹)).symm
  have hzero : (0 : HarrisUnitaryLieModel n I d) ∈ e.source := h.zero_mem_nhd
  have hexp : e 0 = (1 : G¹) := by
    change 1 * h.expG 0 = 1
    rw [h.expG_zero, one_mul]
  have hone : (1 : G¹) ∈ e.target := by
    simpa only [hexp] using e.map_source hzero
  have hlog : e.symm (1 : G¹) = 0 := by
    simpa only [hexp] using e.left_inv hzero
  have hc : ContinuousAt (fun z : G¹ => f.val (leftQuotientMap Δ (z * x))) 1 := by
    apply (e.continuousAt_iff_continuousAt_comp_right hone).2
    rw [hlog]
    change ContinuousAt (fun Y : HarrisUnitaryLieModel n I d =>
      f.val (leftQuotientMap Δ ((1 * harrisUnitaryExp n I d Y) * x))) 0
    simp only [one_mul]
    exact (f.property x).continuousAt
  have hm : ContinuousAt (fun z : G¹ => z * x⁻¹) x :=
    (continuous_id.mul continuous_const).continuousAt
  change ContinuousAt (fun z : G¹ => f.val (leftQuotientMap Δ z)) x
  simpa [Function.comp_def, mul_assoc] using
    hc.comp_of_eq (f := fun z : G¹ => z * x⁻¹) hm (mul_inv_cancel x)

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-- Along a one-parameter subgroup, the derivative of a smooth function at every time `s` is
the Lie derivative evaluated at the translated point. -/
theorem hasDerivAt_rightTranslate_realCurve
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) (f : S∞) (q : Q) (s : ℝ) :
    HasDerivAt (fun t => f.val (rightTranslate Δ (harrisUnitaryRealCurve X hX t) q))
      ((π X f).val (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q)) s := by
  have h0 := hπ _ X (isHarrisUnitaryTangent_realCurve hX) f
    (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q)
  rw [← sub_self s] at h0
  have h1 := h0.comp_sub_const s s
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change f.val (rightTranslate Δ (harrisUnitaryRealCurve X hX t) q) =
    f.val (rightTranslate Δ (harrisUnitaryRealCurve X hX (t - s))
      (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q))
  rw [rightTranslate_mul, ← harrisUnitaryRealCurve_add, add_sub_cancel]

/-- Mean value bound on an interval: a function `ℝ → ℂ` whose derivative is bounded by `ε`
between `0` and `t` moves by at most `ε |t|`. -/
theorem norm_sub_le_of_hasDerivAt_uIcc {φ φ' : ℝ → ℂ} {t ε : ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hb : ∀ s ∈ Set.uIcc 0 t, ‖φ' s‖ ≤ ε) :
    ‖φ t - φ 0‖ ≤ ε * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ')
    (s := Set.uIcc 0 t) (x := 0) (y := t) (fun s _ => (hφ s).hasDerivWithinAt) hb
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [sub_zero, Real.norm_eq_abs] at h

/-- Translating a continuous function along a one-parameter subgroup is jointly continuous in
the time and the point. -/
theorem continuous_rightTranslate_realCurve {X : 𝔤¹} (hX : X ∈ harrisUnitaryRealForm n I d)
    {g : Q → ℂ} (hg : Continuous g) :
    Continuous (fun p : ℝ × Q => g (rightTranslate Δ (harrisUnitaryRealCurve X hX p.1) p.2)) := by
  have h0 : Continuous (fun p : ℝ × Q => harrisUnitaryRealCurve X hX p.1) :=
    (continuous_harrisUnitaryRealCurve hX).comp continuous_fst
  have h1 : Continuous (fun p : ℝ × Q => (harrisUnitaryRealCurve X hX p.1, p.2)) :=
    Continuous.prodMk h0 continuous_snd
  have h2 : Continuous (fun p : ℝ × Q => rightTranslate Δ (harrisUnitaryRealCurve X hX p.1) p.2) := by
    have he : (fun p : ℝ × Q => rightTranslate Δ (harrisUnitaryRealCurve X hX p.1) p.2) =
        fun p => MulOpposite.op (harrisUnitaryRealCurve X hX p.1) • p.2 := by
      funext p
      obtain ⟨s, q⟩ := p
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [he]
    exact continuous_smul.comp ((MulOpposite.continuous_op.comp h0).prodMk continuous_snd)
  exact hg.comp h2

/-- A continuous function on the compact quotient is uniformly continuous along a one-parameter
subgroup: `|g(q exp(s X)) - g(q)| < ε` for all `q` once `|s|` is small. -/
theorem exists_forall_norm_rightTranslate_sub_lt [CompactSpace Q] {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) {g : Q → ℂ} (hg : Continuous g) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ q : Q,
      ‖g (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q) - g q‖ < ε := by
  let Φ : ℝ × Q → ℂ := fun p => g (rightTranslate Δ (harrisUnitaryRealCurve X hX p.1) p.2)
  have hΦ : Continuous Φ := continuous_rightTranslate_realCurve hX hg
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ (Set.univ : Set Q),
      ‖g (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q) - g q‖ < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hq : Φ (0, q) = g q := by
      change g (rightTranslate Δ (harrisUnitaryRealCurve X hX 0) q) = g q
      rw [harrisUnitaryRealCurve_zero, rightTranslate_one]
    have h1 : ∀ᶠ z : ℝ × Q in 𝓝 ((0 : ℝ), q), dist (Φ z) (g q) < ε / 2 := by
      have hc : Tendsto Φ (𝓝 ((0 : ℝ), q)) (𝓝 (g q)) := by
        rw [← hq]
        exact hΦ.continuousAt
      exact hc.eventually (Metric.ball_mem_nhds _ hε2)
    have h2 : ∀ᶠ z : ℝ × Q in 𝓝 ((0 : ℝ), q), dist (g z.2) (g q) < ε / 2 := by
      have hc : Tendsto (fun z : ℝ × Q => g z.2) (𝓝 ((0 : ℝ), q)) (𝓝 (g q)) :=
        (hg.comp continuous_snd).continuousAt
      exact hc.eventually (Metric.ball_mem_nhds _ hε2)
    filter_upwards [h1, h2] with z hz1 hz2
    calc ‖g (rightTranslate Δ (harrisUnitaryRealCurve X hX z.1) z.2) - g z.2‖
        = dist (Φ z) (g z.2) := (dist_eq_norm _ _).symm
      _ ≤ dist (Φ z) (g q) + dist (g z.2) (g q) := dist_triangle_right _ _ _
      _ < ε := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun s hs q => hball (by rwa [Real.dist_eq, sub_zero]) q trivial⟩

/-- The difference quotients of right translation along a one-parameter subgroup converge
uniformly on the compact quotient: `|f(q exp(t X)) - f(q) - t (π(X) f)(q)| ≤ ε |t|` for all
`q` once `t` is small. -/
theorem eventually_norm_rightTranslate_sub_le [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) (f : S∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q : Q,
      ‖f.val (rightTranslate Δ (harrisUnitaryRealCurve X hX t) q) - f.val q -
        (t : ℂ) * (π X f).val q‖ ≤ ε * |t| := by
  obtain ⟨δ, hδ, hunif⟩ := exists_forall_norm_rightTranslate_sub_lt (Δ := Δ) hX
    (continuous_smoothQuotient_val (π X f)) hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {t} ht q => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have hφ (s : ℝ) : HasDerivAt
      (fun s : ℝ => f.val (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q) -
        (s : ℂ) * (π X f).val q)
      ((π X f).val (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q) - (π X f).val q) s := by
    have h1 := hasDerivAt_rightTranslate_realCurve hπ hX f q s
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * (π X f).val q) ((π X f).val q) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).mul_const ((π X f).val q)
    exact h1.sub h2
  have hb : ∀ s ∈ Set.uIcc 0 t,
      ‖(π X f).val (rightTranslate Δ (harrisUnitaryRealCurve X hX s) q) - (π X f).val q‖ ≤ ε := by
    intro s hs
    have h := Set.abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero] at h
    exact (hunif s (lt_of_le_of_lt h ht) q).le
  have hmvt := norm_sub_le_of_hasDerivAt_uIcc hφ hb
  simp only [harrisUnitaryRealCurve_zero, rightTranslate_one, Complex.ofReal_zero, zero_mul,
    sub_zero] at hmvt
  convert hmvt using 2
  ring

/-! ## The derivative in the square mean -/

/-- A uniform bound on a smooth function bounds the norm of its square-integrable class. -/
theorem HarrisUnitaryQuotientL2.norm_smoothEmbedding_le (L : HarrisUnitaryQuotientL2 n I d Δ)
    (u : S∞) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ q, ‖u.val q‖ ≤ C) :
    ‖L.smoothEmbedding u‖ ≤ measureUnivNNReal L.measure ^ (2 : ℝ≥0∞).toReal⁻¹ * C := by
  have := L.finite
  exact Lp.norm_le_of_ae_bound hC ((L.smoothEmbedding_apply u).mono fun q hq => by
    rw [hq]
    exact hu q)

/-- Right translation is differentiable in the square mean along one-parameter subgroups of
the real form, with derivative the class of `π(X) f`. -/
theorem tendsto_rightAction_slope [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) (L : HarrisUnitaryQuotientL2 n I d Δ) (f : S∞) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
        (L.rightAction (harrisUnitaryRealCurve X hX t) (L.smoothEmbedding f) -
          L.smoothEmbedding f))
      (𝓝[≠] 0) (𝓝 (L.smoothEmbedding (π X f))) := by
  let c := harrisUnitaryRealCurve X hX
  let C : ℝ := measureUnivNNReal L.measure ^ (2 : ℝ≥0∞).toReal⁻¹
  have hC : 0 ≤ C := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have hev := eventually_norm_rightTranslate_sub_le hπ hX f hε'
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  let u : S∞ := (t : ℂ)⁻¹ • (R (c t) f - f) - π X f
  have hu : (t : ℂ)⁻¹ • (L.rightAction (c t) (L.smoothEmbedding f) - L.smoothEmbedding f) -
      L.smoothEmbedding (π X f) = L.smoothEmbedding u := by
    rw [← L.smoothEmbedding_equivariant]
    simp only [u, map_sub, map_smul]
  have hbound : ∀ q, ‖u.val q‖ ≤ ε / (C + 1) := by
    intro q
    have hq := ht q
    have htq : u.val q = (t : ℂ)⁻¹ *
        (f.val (rightTranslate Δ (c t) q) - f.val q - (t : ℂ) * (π X f).val q) := by
      change (t : ℂ)⁻¹ * (f.val (rightTranslate Δ (c t) q) - f.val q) - (π X f).val q = _
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0'
      linear_combination ((π X f).val q) * inv_mul_cancel₀ htc
    rw [htq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |t| := abs_pos.mpr ht0'
    rw [inv_mul_le_iff₀ hpos]
    linarith [hq, mul_comm (ε / (C + 1)) |t|]
  rw [Real.dist_eq, sub_zero, abs_norm, hu]
  calc ‖L.smoothEmbedding u‖ ≤ C * (ε / (C + 1)) :=
        L.norm_smoothEmbedding_le u hε'.le hbound
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

/-! ## Extension from the real form -/

/-- The real form of the norm-one Lie algebra spans it over `ℂ`. -/
theorem span_harrisUnitaryRealForm (hn : 0 < n) :
    Submodule.span ℂ (harrisUnitaryRealForm n I d) = ⊤ :=
  (harrisUnitaryStabilizerPair_isCompatible (I := I) (d := d) hn).span_realForm

/-- A property of Lie algebra vectors that holds on the real form and is closed under linear
combinations holds everywhere. -/
theorem harrisUnitaryRealForm_induction (hn : 0 < n) {p : 𝔤¹ → Prop}
    (hreal : ∀ X ∈ harrisUnitaryRealForm n I d, p X) (hzero : p 0)
    (hadd : ∀ X Y, p X → p Y → p (X + Y)) (hsmul : ∀ (c : ℂ) X, p X → p (c • X)) (X : 𝔤¹) :
    p X := by
  have hX : X ∈ Submodule.span ℂ (harrisUnitaryRealForm n I d) := by
    rw [span_harrisUnitaryRealForm hn]
    exact Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem x hx => exact hreal x hx
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-! ## Closed invariant subspaces are stable under the Lie action -/

/-- If the square-integrable class of a smooth function lies in a closed subspace invariant
under right translation, so does the class of every Lie derivative of it. -/
theorem smoothEmbedding_lie_mem [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (X : 𝔤¹) {f : S∞}
    (hf : L.smoothEmbedding f ∈ H) : L.smoothEmbedding (π X f) ∈ H := by
  have key : ∀ X : 𝔤¹, ∀ f : S∞, L.smoothEmbedding f ∈ H → L.smoothEmbedding (π X f) ∈ H := by
    refine harrisUnitaryRealForm_induction (d := d) hn ?_ ?_ ?_ ?_
    · intro X hX f hf
      refine hHc.mem_of_tendsto (tendsto_rightAction_slope hπ hX L f)
        (Eventually.of_forall fun t => ?_)
      exact H.smul_mem _ (H.sub_mem (hHi _ _ hf) hf)
    · intro f _
      rw [map_zero, LinearMap.zero_apply, map_zero]
      exact H.zero_mem
    · intro X Y hX hY f hf
      rw [map_add, LinearMap.add_apply, map_add]
      exact H.add_mem (hX f hf) (hY f hf)
    · intro c X hX f hf
      rw [map_smul, LinearMap.smul_apply, map_smul]
      exact H.smul_mem c (hX f hf)
  exact key X f hf

/-- An operator on the square-integrable space that commutes with right translation and
restricts to a map of smooth functions commutes with the Lie action. -/
theorem lie_apply_comm_of_smoothEmbedding [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (T : Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L.measure)
    (hT : ∀ g x, T (L.rightAction g x) = L.rightAction g (T x)) (p : S∞ →ₗ[ℂ] S∞)
    (hp : ∀ f, L.smoothEmbedding (p f) = T (L.smoothEmbedding f)) (X : 𝔤¹) (f : S∞) :
    π X (p f) = p (π X f) := by
  have key : ∀ X : 𝔤¹, ∀ f : S∞, π X (p f) = p (π X f) := by
    refine harrisUnitaryRealForm_induction (d := d) hn ?_ ?_ ?_ ?_
    · intro X hX f
      apply L.smoothEmbedding_injective
      have h1 := tendsto_rightAction_slope hπ hX L (p f)
      have h2 := ((T.continuous.tendsto _).comp (tendsto_rightAction_slope hπ hX L f))
      rw [← hp] at h2
      refine tendsto_nhds_unique h1 (h2.congr fun t => ?_)
      simp only [Function.comp_apply, map_smul, map_sub, hT, hp]
    · intro f
      rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · intro X Y hX hY f
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hX, hY]
    · intro c X hX f
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hX]
  exact key X f

/-! ## Skewness of the real form -/

/-- The vectors of the real form act by skew-Hermitian operators for the square-integrable
inner product. -/
theorem inner_smoothEmbedding_lie_add [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) (L : HarrisUnitaryQuotientL2 n I d Δ) (f h : S∞) :
    inner ℂ (L.smoothEmbedding (π X f)) (L.smoothEmbedding h) +
      inner ℂ (L.smoothEmbedding f) (L.smoothEmbedding (π X h)) = 0 := by
  let a := L.smoothEmbedding f
  let b := L.smoothEmbedding h
  let c := harrisUnitaryRealCurve X hX
  let F : ℝ → ℂ := fun t =>
    inner ℂ ((t : ℂ)⁻¹ • (L.rightAction (c t) a - a)) (L.rightAction (c t) b) +
      inner ℂ a ((t : ℂ)⁻¹ • (L.rightAction (c t) b - b))
  have hF : ∀ t, F t = 0 := by
    intro t
    have hconj : (starRingEnd ℂ) ((t : ℂ)⁻¹) = (t : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    simp only [F, inner_smul_left, inner_smul_right, hconj, inner_sub_left, inner_sub_right,
      L.inner_preserving]
    ring
  have hb : Tendsto (fun t : ℝ => L.rightAction (c t) b) (𝓝[≠] 0) (𝓝 b) := by
    have hcont : Continuous (fun t : ℝ => L.rightAction (c t) b) :=
      (L.orbit_continuous b).comp (continuous_harrisUnitaryRealCurve hX)
    have h0 := hcont.tendsto 0
    simp only [c, harrisUnitaryRealCurve_zero, map_one, one_apply_eq_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto F (𝓝[≠] 0)
      (𝓝 (inner ℂ (L.smoothEmbedding (π X f)) b + inner ℂ a (L.smoothEmbedding (π X h)))) :=
    ((tendsto_rightAction_slope hπ hX L f).inner hb).add
      (tendsto_const_nhds.inner (tendsto_rightAction_slope hπ hX L h))
  have hzero : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
    have hF' : F = fun _ => 0 := funext hF
    rw [hF']
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero

/-! ## Covariance -/

/-- Right translation intertwines the Lie action with the adjoint action:
`R(g) π(X) = π(Ad(g) X) R(g)`. -/
theorem smoothRightAction_lie (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (g : G¹) (X : 𝔤¹) (f : S∞) :
    R g (π X f) = π (HarrisUnitaryGroup.adjoint n I d g X) (R g f) := by
  have key : ∀ X : 𝔤¹, ∀ f : S∞, R g (π X f) = π (HarrisUnitaryGroup.adjoint n I d g X) (R g f) := by
    refine harrisUnitaryRealForm_induction (d := d) hn ?_ ?_ ?_ ?_
    · intro X hX f
      let γ := harrisUnitaryRealCurve X hX
      have hγ : IsHarrisUnitaryTangent γ X := isHarrisUnitaryTangent_realCurve hX
      apply Subtype.ext
      funext q
      have h1 := hπ γ X hγ f (rightTranslate Δ g q)
      have h2 := hπ (fun t => g * γ t * g⁻¹) _ (hγ.conj g) (R g f) q
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      change f.val (rightTranslate Δ (γ t) (rightTranslate Δ g q)) =
        f.val (rightTranslate Δ g (rightTranslate Δ (g * γ t * g⁻¹) q))
      rw [rightTranslate_mul, rightTranslate_mul, inv_mul_cancel_right]
    · intro f
      simp only [map_zero, LinearMap.zero_apply]
    · intro X Y hX hY f
      simp only [map_add, LinearMap.add_apply, hX, hY]
    · intro c X hX f
      simp only [map_smul, LinearMap.smul_apply, hX]
  exact key X f

/-! ## Compact-finite vectors -/

/-- Let `φ` be a linear action of a finite-dimensional space `𝔤` on `V` satisfying the
covariance `ρ(k) φ(X) = φ(ad(k) X) ρ(k)`. Then `φ(X)` maps finite vectors to finite vectors:
the orbit of `φ(X) v` lies in the finite-dimensional span of the vectors `φ(Y) u` with `u` in
the orbit span of `v`. -/
theorem _root_.Langlands.FiniteVectors.IsFiniteVector.apply_of_covariant {K 𝔤 V : Type*}
    [Monoid K] [AddCommGroup 𝔤] [Module ℂ 𝔤] [Module.Finite ℂ 𝔤] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} (φ : 𝔤 →ₗ[ℂ] Module.End ℂ V) (ad : K → 𝔤 → 𝔤)
    (hcov : ∀ k X v, ρ k (φ X v) = φ (ad k X) (ρ k v)) {v : V}
    (hv : FiniteVectors.IsFiniteVector ρ v) (X : 𝔤) :
    FiniteVectors.IsFiniteVector ρ (φ X v) := by
  have hv' : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hv
  let W : Submodule ℂ V := Submodule.map₂ φ ⊤ (FiniteVectors.orbitSpan ρ v)
  have hW : W.FG := Submodule.FG.map₂ φ (Module.Finite.fg_top) (Module.Finite.iff_fg.mp hv')
  let S : Subrepresentation ρ :=
    { toSubmodule := W
      apply_mem_toSubmodule := by
        intro k w hw
        change w ∈ Submodule.map₂ φ ⊤ (FiniteVectors.orbitSpan ρ v) at hw
        rw [Submodule.map₂_eq_span_image2] at hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨Y, _, u, hu, rfl⟩ := hx
          rw [hcov]
          exact Submodule.apply_mem_map₂ φ Submodule.mem_top
            ((FiniteVectors.orbitSubrepresentation ρ v).apply_mem_toSubmodule k hu)
        | zero => simp
        | add x y _ _ hx hy => simpa using W.add_mem hx hy
        | smul c x _ hx => simpa using W.smul_mem c hx }
  have : Module.Finite ℂ S.toSubmodule := Module.Finite.iff_fg.mpr hW
  exact FiniteVectors.isFiniteVector_of_mem ρ S
    (Submodule.apply_mem_map₂ φ Submodule.mem_top (FiniteVectors.self_mem_orbitSpan ρ v))

omit [DecidableEq I] in
instance : Module.Finite ℂ (HarrisUnitaryLieAlgebra n I) :=
  Module.Finite.pi

/-- The Lie action preserves compact-finite smooth functions. -/
theorem isFiniteVector_lie (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) {f : S∞}
    (hf : FiniteVectors.IsFiniteVector R∞ f) (X : 𝔤¹) :
    FiniteVectors.IsFiniteVector R∞ (π X f) := by
  have hcov : ∀ (k : Kc) (Y : 𝔤¹) (v : S∞),
      R∞ k (π.toLinearMap Y v) =
        π.toLinearMap (HarrisUnitaryGroup.adjoint n I d (k : G¹) Y) (R∞ k v) :=
    fun k Y v => smoothRightAction_lie hn hπ (k : G¹) Y v
  exact FiniteVectors.IsFiniteVector.apply_of_covariant (K := Kc) (ρ := R∞) π.toLinearMap
    (fun (k : Kc) (Y : 𝔤¹) => HarrisUnitaryGroup.adjoint n I d (k : G¹) Y) hcov hf X

/-! ## Evaluation functionals -/

omit [Fintype I] in
/-- Right translation of a fixed point of the quotient is continuous in the group element. -/
theorem continuous_rightTranslate_apply (q : Q) :
    Continuous (fun g : G¹ => rightTranslate Δ g q) := by
  have he : (fun g : G¹ => rightTranslate Δ g q) = fun g => MulOpposite.op g • q := by
    funext g
    induction q using Quotient.inductionOn with
    | h x => rfl
  rw [he]
  exact continuous_smul.comp (MulOpposite.continuous_op.prodMk continuous_const)

/-- On a finite-dimensional subspace, every linear functional is a finite linear combination
of the coordinates of an injective linear map into functions. -/
theorem exists_finsupp_apply_eq_sum {V α : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V →ₗ[ℂ] (α → ℂ)) (he : Function.Injective e) (F : Submodule ℂ V)
    [FiniteDimensional ℂ F] (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ c : α →₀ ℂ, ∀ x ∈ F, ℓ x = ∑ q ∈ c.support, c q * e x q := by
  let Lq : α → F →ₗ[ℂ] ℂ := fun q => LinearMap.proj q ∘ₗ e ∘ₗ F.subtype
  have h : ⨅ q, LinearMap.ker (Lq q) ≤ LinearMap.ker (ℓ ∘ₗ F.subtype) := by
    intro x hx
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
    have hx0 : x = 0 := by
      apply Subtype.ext
      apply he
      funext q
      simpa [Lq] using hx q
    rw [hx0]
    exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  refine ⟨c, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hc ⟨x, hx⟩
  rw [Finsupp.sum, LinearMap.sum_apply] at h1
  simp only [LinearMap.smul_apply, smul_eq_mul, Lq, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply] at h1
  exact h1.symm

/-! ## Restriction to stable subspaces -/

section Restrict

variable (V : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ))

/-- The compact action restricted to a subspace stable under it. -/
def harrisUnitaryRestrictCompact (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) :
    Representation ℂ Kc V :=
  (⟨V, fun k _ hv => hK k _ hv⟩ : Subrepresentation R∞).toRepresentation

@[simp]
theorem harrisUnitaryRestrictCompact_apply (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) (k : Kc)
    (v : V) : ((harrisUnitaryRestrictCompact V hK k v : V) : S∞) = R∞ k v :=
  rfl

/-- A subspace of compact-finite smooth functions stable under the compact action and the Lie
action is a `(𝔤, K)`-module. -/
theorem harrisUnitaryStabilizerPair_isGKModule_restrict (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) (hL : ∀ X : 𝔤¹, ∀ v ∈ V, π X v ∈ V)
    (hfin : ∀ v ∈ V, FiniteVectors.IsFiniteVector R∞ v) :
    (harrisUnitaryStabilizerPair n I d).IsGKModule (harrisUnitaryRestrictCompact V hK)
      (BGChase.restrictLie π V hL) := by
  let ρV : Representation ℂ Kc V := harrisUnitaryRestrictCompact V hK
  let ι : ρV.IntertwiningMap R∞ :=
    { toLinearMap := V.subtype
      isIntertwining' := fun _ => by ext; rfl }
  let e : V →ₗ[ℂ] (Q → ℂ) := S∞.subtype ∘ₗ V.subtype
  have he : Function.Injective e := Subtype.val_injective.comp Subtype.val_injective
  have hfinV : ∀ v : V, FiniteVectors.IsFiniteVector ρV v := fun v =>
    (FiniteVectors.isFiniteVector_map_iff ι Subtype.val_injective v).mp (hfin v.1 v.2)
  refine ⟨hfinV, ?_, ?_, ?_⟩
  · intro v ℓ
    have : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρV v) := hfinV v
    obtain ⟨c, hc⟩ := exists_finsupp_apply_eq_sum e he (FiniteVectors.orbitSpan ρV v) ℓ
    have hfun : (fun k : Kc => ℓ (ρV k v)) =
        fun k : Kc => ∑ q ∈ c.support, c q * (v : S∞).val (rightTranslate Δ (k : G¹) q) := by
      funext k
      exact hc _ (FiniteVectors.action_mem_orbitSpan ρV k v)
    rw [hfun]
    refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
    have hq : Continuous (fun k : Kc => rightTranslate Δ (k : G¹) q) :=
      (continuous_rightTranslate_apply q).comp continuous_subtype_val
    exact (continuous_smoothQuotient_val (v : S∞)).comp hq
  · intro γ X hγ v ℓ
    let F : Submodule ℂ V :=
      FiniteVectors.orbitSpan ρV v ⊔ Submodule.span ℂ {BGChase.restrictLie π V hL X v}
    have : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρV v) := hfinV v
    have : FiniteDimensional ℂ F := Submodule.finiteDimensional_sup _ _
    obtain ⟨c, hc⟩ := exists_finsupp_apply_eq_sum e he F ℓ
    have hfun : (fun t : ℝ => ℓ (ρV (γ t) v)) =
        fun t => ∑ q ∈ c.support, c q * (v : S∞).val (rightTranslate Δ (γ t : G¹) q) := by
      funext t
      exact hc _ (Submodule.mem_sup_left (FiniteVectors.action_mem_orbitSpan ρV (γ t) v))
    have hval : ℓ (BGChase.restrictLie π V hL X v) =
        ∑ q ∈ c.support, c q * (π X (v : S∞)).val q :=
      hc _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    change HasDerivAt (fun t : ℝ => ℓ (ρV (γ t) v))
      (ℓ (BGChase.restrictLie π V hL X v)) 0
    rw [hfun, hval]
    have hγ' : IsHarrisUnitaryTangent (fun t => (γ t : G¹)) X := hγ
    exact HasDerivAt.fun_sum fun q _ => (hπ (fun t => (γ t : G¹)) X hγ' (v : S∞) q).const_mul (c q)
  · intro k X v
    apply Subtype.ext
    exact smoothRightAction_lie hn hπ (k : G¹) X (v : S∞)

/-- The square-integrable inner product on a stable subspace of smooth functions is a positive
definite Hermitian form invariant under the compact action. -/
def harrisUnitaryRestrictForm (L : HarrisUnitaryQuotientL2 n I d Δ)
    (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) :
    InvariantPositiveForm (harrisUnitaryRestrictCompact V hK) where
  inner v w := inner ℂ (L.smoothEmbedding (v : S∞)) (L.smoothEmbedding (w : S∞))
  conj_inner_symm v w := inner_conj_symm _ _
  re_inner_nonneg v := inner_self_nonneg
  add_left u v w := by
    simp only [Submodule.coe_add, map_add, inner_add_left]
  smul_left v w c := by
    simp only [Submodule.coe_smul, map_smul, inner_smul_left]
  definite v hv := by
    have h0 : L.smoothEmbedding (v : S∞) = 0 := inner_self_eq_zero.mp hv
    exact Subtype.ext (L.smoothEmbedding_injective (h0.trans (map_zero _).symm))
  invariant k v w := by
    change inner ℂ (L.smoothEmbedding (R (k : G¹) (v : S∞)))
      (L.smoothEmbedding (R (k : G¹) (w : S∞))) =
      inner ℂ (L.smoothEmbedding (v : S∞)) (L.smoothEmbedding (w : S∞))
    rw [L.smoothEmbedding_equivariant, L.smoothEmbedding_equivariant, L.inner_preserving]

@[simp]
theorem harrisUnitaryRestrictForm_inner (L : HarrisUnitaryQuotientL2 n I d Δ)
    (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) (v w : V) :
    (harrisUnitaryRestrictForm V L hK).inner v w =
      inner ℂ (L.smoothEmbedding (v : S∞)) (L.smoothEmbedding (w : S∞)) :=
  rfl

/-- A stable subspace of smooth functions is unitarizable for the square-integrable inner
product: the real form acts by skew-Hermitian operators. -/
theorem harrisUnitaryStabilizerPair_isUnitarizable_restrict [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ)
    (hK : ∀ k : Kc, ∀ v ∈ V, R∞ k v ∈ V) (hL : ∀ X : 𝔤¹, ∀ v ∈ V, π X v ∈ V) :
    (harrisUnitaryStabilizerPair n I d).IsUnitarizable (harrisUnitaryRestrictCompact V hK)
      (BGChase.restrictLie π V hL) :=
  ⟨harrisUnitaryRestrictForm V L hK, fun _ hX v w =>
    inner_smoothEmbedding_lie_add hπ hX L (v : S∞) (w : S∞)⟩

end Restrict

/-! ## Compact-finite smooth constituents -/

/-- The compact-finite smooth functions whose square-integrable class lies in `H`. -/
def harrisUnitaryConstituent (L : HarrisUnitaryQuotientL2 n I d Δ)
    (H : Submodule ℂ (Lp ℂ 2 L.measure)) : Submodule ℂ S∞ :=
  H.comap L.smoothEmbedding ⊓ (FiniteVectors.subrepresentation R∞).toSubmodule

theorem mem_harrisUnitaryConstituent {L : HarrisUnitaryQuotientL2 n I d Δ}
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} {v : S∞} :
    v ∈ harrisUnitaryConstituent L H ↔
      L.smoothEmbedding v ∈ H ∧ FiniteVectors.IsFiniteVector R∞ v :=
  Iff.rfl

/-- The constituent of an invariant subspace is stable under the compact action. -/
theorem harrisUnitaryConstituent_compact (L : HarrisUnitaryQuotientL2 n I d Δ)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    ∀ k : Kc, ∀ v ∈ harrisUnitaryConstituent L H, R∞ k v ∈ harrisUnitaryConstituent L H := by
  rintro k v ⟨hv1, hv2⟩
  refine ⟨?_, FiniteVectors.IsFiniteVector.action hv2 k⟩
  change L.smoothEmbedding (R (k : G¹) v) ∈ H
  rw [L.smoothEmbedding_equivariant]
  exact hHi _ _ hv1

/-- The constituent of a closed invariant subspace is stable under the Lie action. -/
theorem harrisUnitaryConstituent_lie [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    ∀ X : 𝔤¹, ∀ v ∈ harrisUnitaryConstituent L H, π X v ∈ harrisUnitaryConstituent L H := by
  rintro X v ⟨hv1, hv2⟩
  exact ⟨smoothEmbedding_lie_mem hn hπ L hHc hHi X hv1, isFiniteVector_lie hn hπ hv2 X⟩

/-- The constituent of a closed invariant subspace is a unitarizable `(𝔤, K)`-module. -/
theorem harrisUnitaryConstituent_isGKModule [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    (harrisUnitaryStabilizerPair n I d).IsGKModule
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
        (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)) ∧
      (harrisUnitaryStabilizerPair n I d).IsUnitarizable
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
        (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)) :=
  ⟨harrisUnitaryStabilizerPair_isGKModule_restrict _ hn hπ _ _ fun _ hv => hv.2,
    harrisUnitaryStabilizerPair_isUnitarizable_restrict _ hπ L _ _⟩

/-- A closed irreducible invariant subspace whose compact-finite smooth constituent is an
irreducible admissible `(𝔤, K)`-module gives a summand of the Matsushima decomposition. -/
def HarrisUnitaryMatsushimaSummand.ofHilbert [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (H : Submodule ℂ (Lp ℂ 2 L.measure))
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hirr : IsIrreducibleGKModule
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)))
    (hadm : IsAdmissibleGKModule
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))) :
    HarrisUnitaryMatsushimaSummand n I d Δ L π where
  hilbert := H
  hilbert_closed := hHc
  hilbert_invariant := hHi
  hilbert_nonzero := hH0
  hilbert_irreducible := hHirr
  space := harrisUnitaryConstituent L H
  space_eq := rfl
  compactAction := harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi)
  lieAction := BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)
  compactAction_apply _ _ := rfl
  lieAction_apply _ _ := rfl
  isGKModule := (harrisUnitaryConstituent_isGKModule hn hπ L hHc hHi).1
  irreducible := hirr
  admissible := hadm
  unitarizable := (harrisUnitaryConstituent_isGKModule hn hπ L hHc hHi).2

end Langlands.Shimura
