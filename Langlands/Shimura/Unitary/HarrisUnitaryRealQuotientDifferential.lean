import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient
import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.SimilitudeSmoothFunctions

/-! # Real right derivatives on the Harris norm-one quotients -/

noncomputable section

open Filter NormedSpace
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration SimilitudeCalculus

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "exp₁" => harrisUnitaryExp n I d

private abbrev unitaryElement (x : G¹) : M := x.val.val

theorem hasDerivAt_harrisUnitaryExp (Y : 𝔤₀) :
    HasDerivAt (fun t : ℝ => ((exp₁ (t • Y) : Mˣ) : M)) (Y : M) 0 := by
  change HasDerivAt (fun t : ℝ => exp (t • (Y : M))) (Y : M) 0
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : M) (0 : ℝ)
  simpa only [zero_smul, exp_zero, one_mul] using h

private theorem skew_of_hasDerivAt {γ : ℝ → G¹} (hγ0 : γ 0 = 1) {Y : M}
    (hγ : HasDerivAt (fun t => unitaryElement (γ t)) Y 0) : σ Y = -Y := by
  let c : ℝ → M := fun t => unitaryElement (γ t)
  let S := (σ).linear.toContinuousLinearMap
  have hσ : HasDerivAt (fun t => σ (c t)) (σ Y) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h0 : c 0 = 1 := congrArg unitaryElement hγ0
  have hprod : (fun t => c t * σ (c t)) = fun _ => (1 : M) := by
    funext t
    exact ((σ).mem_unitary_iff _).1 (γ t).property
  change HasDerivAt c Y 0 at hγ
  have h := hγ.mul hσ
  change HasDerivAt (fun t => c t * σ (c t)) (Y * σ (c 0) + c 0 * σ Y) 0 at h
  rw [hprod, h0, (σ).apply_one, mul_one, one_mul] at h
  have hs : σ Y + Y = 0 := by
    simpa only [add_comm] using h.unique (hasDerivAt_const (0 : ℝ) (1 : M))
  calc
    σ Y = (σ Y + Y) - Y := (add_sub_cancel_right _ _).symm
    _ = -Y := by rw [hs, zero_sub]

/-- Every ambient derivative of a norm-one curve through the identity lies in the real model. -/
theorem mem_harrisUnitaryLieModel_of_hasDerivAt {γ : ℝ → G¹} (hγ0 : γ 0 = 1) {Y : M}
    (hγ : HasDerivAt (fun t => ((γ t : Mˣ) : M)) Y 0) : Y ∈ 𝔤₀ :=
  (mem_harrisUnitaryLieModel_iff (X := Y)).2 (skew_of_hasDerivAt hγ0 hγ)

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "hUnitary" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)

/-- Pullback of a smooth quotient function is smooth for the actual exponential
manifold charts on the norm-one group. -/
theorem contMDiff_harrisUnitarySmoothQuotient_pullback (f : harrisUnitarySmoothQuotient n I d Δ) :
    letI := (hUnitary).chartedSpace
    ContMDiff 𝓘(ℝ, 𝔤₀) 𝓘(ℝ, ℂ) ∞ (fun g : G¹ => f.val (leftQuotientMap Δ g)) := by
  let h := hUnitary
  let _ := h.chartedSpace
  let _ := h.lieGroup ∞
  have hs : ContMDiff 𝓘(ℝ, 𝔤₀) 𝓘(ℝ, ℂ) ∞ (fun g : G¹ => f.val (leftQuotientMap Δ g⁻¹)) := by
    intro g
    apply h.contMDiffAt_iff_expG.mpr
    have hneg : ContDiff ℝ ∞ (fun Y : 𝔤₀ => -Y) := contDiff_id.neg
    have hbase : ContDiffAt ℝ ∞ (fun Y => f.val (leftQuotientMap Δ (exp₁ Y * g⁻¹)))
        ((fun Y : 𝔤₀ => -Y) 0) := by
      simpa only [neg_zero] using f.property g⁻¹
    change ContDiffAt ℝ ∞ (fun Y : 𝔤₀ => f.val (leftQuotientMap Δ ((g * exp₁ Y)⁻¹))) 0
    have hfun : (fun Y : 𝔤₀ => f.val (leftQuotientMap Δ ((g * exp₁ Y)⁻¹))) =
        (fun Y => f.val (leftQuotientMap Δ (exp₁ Y * g⁻¹))) ∘ (fun Y : 𝔤₀ => -Y) := by
      funext Y
      rw [Function.comp_apply, mul_inv_rev, show exp₁ (-Y) = (exp₁ Y)⁻¹ from h.expG_neg Y]
    rw [hfun]
    exact hbase.comp 0 hneg.contDiffAt
  have hi : ContMDiff 𝓘(ℝ, 𝔤₀) 𝓘(ℝ, 𝔤₀) ∞ (fun g : G¹ => g⁻¹) := contMDiff_inv 𝓘(ℝ, 𝔤₀) ∞
  simpa only [Function.comp_def, inv_inv] using hs.comp hi

private theorem smoothQuotient_ambientModel (f : harrisUnitarySmoothQuotient n I d Δ) (x : G¹) :
    ∃ (Ω : Set M) (F : M → ℂ), IsOpen Ω ∧ unitaryElement x ∈ Ω ∧
      ContDiffOn ℝ ∞ F Ω ∧ ∀ g : G¹, unitaryElement g ∈ Ω →
        f.val (leftQuotientMap Δ g) = F (unitaryElement g) := by
  let h := hUnitary
  let e := expPartialHomeomorph M
  let R : M →L[ℝ] M := (LinearMap.mulRight ℝ (unitaryElement x⁻¹)).toContinuousLinearMap
  let chart : M → 𝔤₀ := fun y => subspaceProj 𝔤₀ (e.symm (R y))
  let φ : 𝔤₀ → ℂ := fun Y => f.val (leftQuotientMap Δ (exp₁ Y * x))
  let _ := h.chartedSpace
  let _ := h.lieGroup ∞
  have hs' := contMDiff_harrisUnitarySmoothQuotient_pullback Δ f
  have hφ : ContDiff ℝ ∞ φ := (hs'.comp (h.contMDiff_expG.mul contMDiff_const)).contDiff
  have hxR : R (unitaryElement x) = 1 := by
    change ((x.val * x.val⁻¹ : Mˣ) : M) = 1
    simp
  have hchart : ContDiffOn ℝ ∞ chart (R ⁻¹' h.nhdOne) :=
    ((subspaceProj 𝔤₀).contDiff.comp_contDiffOn
      ((contDiffOn_expPartialHomeomorph_symm M).mono h.nhdOne_subset_target)).comp
        R.contDiff.contDiffOn (fun _ hy => hy)
  refine ⟨R ⁻¹' h.nhdOne, φ ∘ chart, h.isOpen_nhdOne.preimage R.continuous, ?_,
    hφ.comp_contDiffOn hchart, ?_⟩
  · change R (unitaryElement x) ∈ h.nhdOne
    rw [hxR]
    exact h.one_mem_nhdOne
  · intro g hg
    have hg' : unitaryElement (g * x⁻¹) ∈ h.nhdOne := hg
    have he : exp₁ (chart (unitaryElement g)) = g * x⁻¹ := by
      apply Subtype.ext
      apply Units.ext
      change exp (subspaceProj 𝔤₀ (e.symm (unitaryElement (g * x⁻¹))) : M) = _
      rw [subspaceProj_of_mem (h.symm_mem_lie hg'), h.exp_symm hg']
    change f.val (leftQuotientMap Δ g) =
      f.val (leftQuotientMap Δ (exp₁ (chart (unitaryElement g)) * x))
    rw [he, inv_mul_cancel_right]

/-- Smooth left-quotient functions are continuous for the quotient topology. -/
theorem continuous_harrisUnitarySmoothQuotient (f : harrisUnitarySmoothQuotient n I d Δ) :
    Continuous f.val := by
  apply (leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff.mpr
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨Ω, F, hΩ, hx, hF, hf⟩ := smoothQuotient_ambientModel Δ f x
  have hg := (continuous_val_val G¹).continuousAt (x := x)
  apply ((hF.continuousOn.continuousAt (hΩ.mem_nhds hx)).comp hg).congr
  exact Filter.mem_of_superset (hg.preimage_mem_nhds (hΩ.mem_nhds hx)) fun g hg => (hf g hg).symm

private theorem hasDerivAt_smoothQuotient_of_ambientModel {f : LeftQuotient Δ → ℂ}
    {Ω : Set M} {F : M → ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hf : ∀ g : G¹, unitaryElement g ∈ Ω → f (leftQuotientMap Δ g) = F (unitaryElement g))
    {x : G¹} (hx : unitaryElement x ∈ Ω) {γ : ℝ → G¹} (hγ0 : γ 0 = 1) {Y : M}
    (hγ : HasDerivAt (fun t => unitaryElement (γ t)) Y 0) :
    HasDerivAt (fun t => f (leftQuotientMap Δ (x * γ t)))
      (fderiv ℝ F (unitaryElement x) (unitaryElement x * Y)) 0 := by
  have hcurve : HasDerivAt (fun t => unitaryElement (x * γ t)) (unitaryElement x * Y) 0 :=
    hγ.const_mul _
  have hx0 : unitaryElement (x * γ 0) = unitaryElement x := by rw [hγ0, mul_one]
  have hF' := ((hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  refine (HasFDerivAt.comp_hasDerivAt_of_eq 0 hF' hcurve hx0.symm).congr_of_eventuallyEq ?_
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), unitaryElement (x * γ t) ∈ Ω :=
    hcurve.continuousAt.preimage_mem_nhds (by rw [hx0]; exact hΩ.mem_nhds hx)
  filter_upwards [hstay] with t ht
  exact hf (x * γ t) ht

/-- The real right derivative along an exponential curve on the left quotient. -/
def harrisUnitaryRealRightDerivative (Y : 𝔤₀) (f : LeftQuotient Δ → ℂ) :
    LeftQuotient Δ → ℂ :=
  fun x => deriv (fun t : ℝ => f (rightTranslate Δ (exp₁ (t • Y)) x)) 0

private theorem unitaryExp_zero : exp₁ (0 : 𝔤₀) = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact exp_zero

private theorem rightDerivative_eq_fieldDerivative {f : LeftQuotient Δ → ℂ}
    {Ω : Set M} {F : M → ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hf : ∀ g : G¹, unitaryElement g ∈ Ω → f (leftQuotientMap Δ g) = F (unitaryElement g))
    (Y : 𝔤₀) (x : G¹) (hx : unitaryElement x ∈ Ω) :
    harrisUnitaryRealRightDerivative Δ Y f (leftQuotientMap Δ x) =
      fieldDerivative F ((LinearMap.mulRight ℝ (Y : M)).toContinuousLinearMap)
        (unitaryElement x) := by
  exact (hasDerivAt_smoothQuotient_of_ambientModel Δ hΩ hF hf hx
    (γ := fun t => exp₁ (t • Y))
    (by rw [zero_smul, unitaryExp_zero]) (hasDerivAt_harrisUnitaryExp Y)).deriv

/-- Right translation differentiated in a real exponential direction, as an operator
on the smooth quotient functions. -/
def harrisUnitaryRealRightAction :
    𝔤₀ →ₗ[ℝ] Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ) :=
  harrisUnitaryRealDerivativeLinear (Δ := Δ)

@[simp]
theorem harrisUnitaryRealRightAction_apply (Y : 𝔤₀) (f : harrisUnitarySmoothQuotient n I d Δ)
    (x : LeftQuotient Δ) :
    (harrisUnitaryRealRightAction Δ Y f).val x = harrisUnitaryRealRightDerivative Δ Y f.val x := rfl

/-- The ambient matrix formula for a curve through the identity of the norm-one group. -/
theorem harrisUnitaryRealRightAction_hasDerivAt (Y : 𝔤₀) (f : harrisUnitarySmoothQuotient n I d Δ)
    (x : LeftQuotient Δ)
    {γ : ℝ → G¹} (hγ0 : γ 0 = 1)
    (hγ : HasDerivAt (fun t => ((γ t : Mˣ) : M)) (Y : M) 0) :
    HasDerivAt (fun t => f.val (rightTranslate Δ (γ t) x))
      ((harrisUnitaryRealRightAction Δ Y f).val x) 0 := by
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨Ω, F, hΩ, hx, hF, hf⟩ := smoothQuotient_ambientModel Δ f x
    change HasDerivAt (fun t => f.val (rightTranslate Δ (γ t) (leftQuotientMap Δ x)))
      (harrisUnitaryRealRightDerivative Δ Y f.val (leftQuotientMap Δ x)) 0
    rw [rightDerivative_eq_fieldDerivative Δ hΩ hF hf _ x hx]
    exact hasDerivAt_smoothQuotient_of_ambientModel Δ hΩ hF hf hx hγ0 hγ

/-- Along the one-parameter subgroup the same right derivative gives the derivative
at every parameter. -/
theorem harrisUnitaryRealRightAction_hasDerivAt_exp (Y : 𝔤₀)
    (f : harrisUnitarySmoothQuotient n I d Δ)
    (x : LeftQuotient Δ) (s : ℝ) :
    HasDerivAt (fun t => f.val (rightTranslate Δ (harrisUnitaryExp n I d (t • Y)) x))
      ((harrisUnitaryRealRightAction Δ Y f).val
        (rightTranslate Δ (harrisUnitaryExp n I d (s • Y)) x)) s := by
  let h := isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
  let c : ℝ → G¹ := fun t => harrisUnitaryExp n I d (t • Y)
  have h0 : c 0 = 1 := by
    show harrisUnitaryExp n I d ((0 : ℝ) • Y) = 1
    rw [zero_smul]
    exact unitaryExp_zero
  have hd := harrisUnitaryRealRightAction_hasDerivAt Δ Y f (rightTranslate Δ (c s) x)
    h0 (hasDerivAt_harrisUnitaryExp Y)
  have hs := hd.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  convert hs using 1
  · funext t
    change f.val (rightTranslate Δ (c t) x) =
      f.val (rightTranslate Δ (c (t - s)) (rightTranslate Δ (c s) x))
    rw [rightTranslate_mul]
    change f.val (rightTranslate Δ (h.expG (t • Y)) x) =
      f.val (rightTranslate Δ (h.expG (s • Y) * h.expG ((t - s) • Y)) x)
    rw [← h.expG_add_smul, show s + (t - s) = t by ring]
  · rw [one_smul]

/-- Commuting the two real right derivatives gives the action of the matrix commutator. -/
theorem harrisUnitaryRealRightAction_lie (X Y Z : 𝔤₀)
    (hZ : (Z : M) = (X : M) * Y - (Y : M) * X) :
    ⁅harrisUnitaryRealRightAction Δ X, harrisUnitaryRealRightAction Δ Y⁆ =
      harrisUnitaryRealRightAction Δ Z := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨Ω, F, hΩ, hx, hF, hf⟩ := smoothQuotient_ambientModel Δ f x
    let SX := (LinearMap.mulRight ℝ (X : M)).toContinuousLinearMap
    let SY := (LinearMap.mulRight ℝ (Y : M)).toContinuousLinearMap
    have hX := rightDerivative_eq_fieldDerivative Δ hΩ hF hf X
    have hY := rightDerivative_eq_fieldDerivative Δ hΩ hF hf Y
    change harrisUnitaryRealRightDerivative Δ X (harrisUnitaryRealRightDerivative Δ Y f.val)
        (leftQuotientMap Δ x) -
      harrisUnitaryRealRightDerivative Δ Y (harrisUnitaryRealRightDerivative Δ X f.val)
        (leftQuotientMap Δ x) = harrisUnitaryRealRightDerivative Δ Z f.val (leftQuotientMap Δ x)
    rw [rightDerivative_eq_fieldDerivative Δ hΩ (contDiffOn_fieldDerivative hΩ hF SY) hY X x hx,
      rightDerivative_eq_fieldDerivative Δ hΩ (contDiffOn_fieldDerivative hΩ hF SX) hX Y x hx,
      fieldDerivative_commutator hΩ hF _ _ hx, rightDerivative_eq_fieldDerivative Δ hΩ hF hf Z x hx]
    change fderiv ℝ F (unitaryElement x) (((unitaryElement x * X) * Y) -
      ((unitaryElement x * Y) * X)) = fderiv ℝ F (unitaryElement x) (unitaryElement x * Z)
    rw [hZ, mul_sub, mul_assoc, mul_assoc]

end Langlands.Shimura
