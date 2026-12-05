import Langlands.Shimura.Unitary.HarrisBallLinearDerivative
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-! # The norm-one Lie action on polynomial vectors -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Matrix.Norms.Operator Topology InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "Ad" => HarrisUnitaryGroup.adjoint (r + 1) I d

variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "E" => ballPolynomialDomain W
local notation "π" => ballUnitaryAction d τ
local notation "D" => ballPolynomialComplexDerivative W τ hτ hW (d := d)

omit [Fintype I] in
/-- The ambient norm-one action preserves the inner product. -/
theorem inner_ballUnitaryAction (g : G) (v w : L²) :
    ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (π g)).mp
    (norm_ballInduced_apply _ _ _ g) v w

set_option maxHeartbeats 600000 in
private theorem mixed_skew {β : ℝ → G} {Y : L} (hβ : IsHarrisUnitaryTangent β Y)
    (g : G) (v w : E) :
    ⟪π g (D (Ad g⁻¹ Y) v : L²), (w : L²)⟫_ℂ +
      ⟪π g (v : L²), (D Y w : L²)⟫_ℂ = 0 := by
  have h₁ := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW (hβ.conj g⁻¹) v
  have h₂ := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW hβ w
  have h₃ := ((π g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
  change HasDerivAt (fun t => π g (π (g⁻¹ * β t * g⁻¹⁻¹) (v : L²)))
    (π g (D (Ad g⁻¹ Y) v : L²)) 0 at h₃
  have h := h₃.inner (𝕜 := ℂ) h₂
  have he (t : ℝ) : π g (π (g⁻¹ * β t * g⁻¹⁻¹) (v : L²)) = π (β t) (π g (v : L²)) := by
    have hg : g * (g⁻¹ * β t * g⁻¹⁻¹) = β t * g := by
      rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have ha := congrArg (fun k : G => π k (v : L²)) hg
    change π (g * (g⁻¹ * β t * g⁻¹⁻¹)) (v : L²) = π (β t * g) (v : L²) at ha
    simpa only [map_mul, mul_apply_eq_comp] using ha
  have he' : (fun t => ⟪π g (π (g⁻¹ * β t * g⁻¹⁻¹) (v : L²)),
      π (β t) (w : L²)⟫_ℂ) = fun _ => ⟪π g (v : L²), (w : L²)⟫_ℂ := by
    funext t
    rw [he, inner_ballUnitaryAction]
  rw [he'] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) ⟪π g (v : L²), (w : L²)⟫_ℂ)
  change ⟪π g (π (g⁻¹ * β 0 * g⁻¹⁻¹) (v : L²)), (D Y w : L²)⟫_ℂ +
    ⟪π g (D (Ad g⁻¹ Y) v : L²), π (β 0) (w : L²)⟫_ℂ = 0 at hz
  rw [he 0, hβ.1, map_one, one_apply_eq_self, one_apply_eq_self, add_comm] at hz
  exact hz

/-- The infinitesimal action of a real tangent is skew on polynomial vectors. -/
theorem ballPolynomialDerivative_inner_add {β : ℝ → G} {Y : L}
    (hβ : IsHarrisUnitaryTangent β Y) (v w : E) :
    ⟪(D Y v : L²), (w : L²)⟫_ℂ + ⟪(v : L²), (D Y w : L²)⟫_ℂ = 0 := by
  simpa only [inv_one, map_one, Module.End.one_apply, one_apply_eq_self] using
    mixed_skew W τ hτ hW hβ 1 v w

/-- Differentiating a vector valued curve inside a jointly continuous action. -/
private theorem hasDerivAt_action_curve {γ : ℝ → G} (hγ : ContinuousAt γ 0) (hγ₀ : γ 0 = 1)
    {f : ℝ → L²} {f' w : L²} (hf : HasDerivAt f f' 0)
    (hw : HasDerivAt (fun t => π (γ t) (f 0)) w 0) :
    HasDerivAt (fun t => π (γ t) (f t)) (f' + w) 0 := by
  have hpair := (hγ.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hf.tendsto_slope
  have ha := ((continuous_ballUnitaryAction τ).tendsto (γ 0, f')).comp hpair
  have h := ha.add hw.tendsto_slope
  rw [hγ₀, map_one, one_apply_eq_self] at h
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change π (γ t) (slope f 0 t) + slope (fun s => π (γ s) (f 0)) 0 t = _
  simp only [slope_def_module, ContinuousLinearMap.map_smul_of_tower, map_sub, hγ₀, map_one,
    one_apply_eq_self, ← smul_add]
  abel_nf

private theorem hasDerivAt_inverseAdjoint_matrices {γ : ℝ → G} {X : L}
    (hγ : IsHarrisUnitaryTangent γ X) (Y : L) :
    HasDerivAt (fun t => (Ad (γ t)⁻¹ Y).matrices) (-⁅X, Y⁆).matrices 0 := by
  let σ := harrisArchimedeanInvolution (r + 1) I d
  let σL : M →L[ℝ] M := σ.linear.toContinuousLinearMap
  have hi := σL.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt_matrix
  change HasDerivAt (fun t => σ (harrisUnitaryMatrix (γ t))) (σ X.matrices) 0 at hi
  rw [mem_harrisUnitaryLieModel_iff.mp hγ.mem_lieModel] at hi
  have hInv : (fun t => σ (harrisUnitaryMatrix (γ t))) =
      fun t => harrisUnitaryMatrix (γ t)⁻¹ :=
    funext fun t => harrisArchimedeanInvolution_harrisUnitaryMatrix (γ t)
  rw [hInv] at hi
  have ha := (hi.mul_const Y.matrices).mul hγ.hasDerivAt_matrix
  have h1 : harrisUnitaryMatrix (1 : G) = 1 := rfl
  simp only [hγ.1, inv_one, h1, mul_one, one_mul, neg_mul] at ha
  have he : -(X.matrices * Y.matrices) + Y.matrices * X.matrices = (-⁅X, Y⁆).matrices := by
    change _ = -(X.matrices * Y.matrices - Y.matrices * X.matrices)
    abel
  rw [he] at ha
  exact ha

private theorem map_lie_of_tangents {α β : ℝ → G} {X Y : L}
    (hα : IsHarrisUnitaryTangent α X) (hβ : IsHarrisUnitaryTangent β Y)
    (hαc : ContinuousAt α 0) : D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
  apply LinearMap.ext
  intro v
  have hp (w : E) :
      ⟪(D X (D Y v) : L²) - (D Y (D X v) : L²) - (D ⁅X, Y⁆ v : L²), (w : L²)⟫_ℂ = 0 := by
    let b : M →ₗ[ℂ] L := {
      toFun := HarrisUnitaryLieAlgebra.mk
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    let A : M →L[ℝ] L² :=
      ((ballPolynomialDomain W).subtype ∘ₗ LinearMap.flip D v ∘ₗ b).toContinuousLinearMap.restrictScalars ℝ
    have hb := A.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_inverseAdjoint_matrices hα Y)
    change HasDerivAt (fun t => (D (Ad (α t)⁻¹ Y) v : L²)) (D (-⁅X, Y⁆) v : L²) 0 at hb
    have hAd : Ad (α 0)⁻¹ Y = Y := by rw [hα.1, inv_one, map_one, Module.End.one_apply]
    have hconst := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW hα (D Y v)
    have hfirst := hasDerivAt_action_curve τ hαc hα.1 hb (by rw [hAd]; exact hconst)
    have hsecond := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW hα v
    have hw : HasDerivAt (fun _ : ℝ => (w : L²)) 0 0 := hasDerivAt_const _ _
    have hw' : HasDerivAt (fun _ : ℝ => (D Y w : L²)) 0 0 := hasDerivAt_const _ _
    have hd := (hfirst.inner (𝕜 := ℂ) hw).add (hsecond.inner (𝕜 := ℂ) hw')
    change HasDerivAt (fun t => ⟪π (α t) (D (Ad (α t)⁻¹ Y) v : L²), (w : L²)⟫_ℂ +
      ⟪π (α t) (v : L²), (D Y w : L²)⟫_ℂ) _ 0 at hd
    have hzero : (fun t => ⟪π (α t) (D (Ad (α t)⁻¹ Y) v : L²), (w : L²)⟫_ℂ +
        ⟪π (α t) (v : L²), (D Y w : L²)⟫_ℂ) = fun _ => 0 :=
      funext fun t => mixed_skew W τ hτ hW hβ (α t) v w
    rw [hzero] at hd
    have hz := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have hs := ballPolynomialDerivative_inner_add W τ hτ hW hβ (D X v) w
    simp only [inner_zero_right, zero_add, inner_add_left, map_neg, LinearMap.neg_apply,
      Submodule.coe_neg, inner_neg_left] at hz
    simp only [inner_sub_left]
    linear_combination hz - hs
  let u : E := D X (D Y v) - D Y (D X v) - D ⁅X, Y⁆ v
  have hu : ⟪(u : L²), (u : L²)⟫_ℂ = 0 := hp u
  have huz : u = 0 := Subtype.ext (inner_self_eq_zero.mp hu)
  change D ⁅X, Y⁆ v = D X (D Y v) - D Y (D X v)
  exact (sub_eq_zero.mp huz).symm

/-- The complexified Lie action of the norm-one group on the weighted polynomial domain. -/
def ballPolynomialLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ E where
  __ := D
  map_lie' {X Y} := by
    change D ⁅X, Y⁆ = ⁅D X, D Y⁆
    let R := harrisUnitaryLieRealForm (r + 1) I d
    have h (x y : HarrisUnitaryLieModel (r + 1) I d) :
        D ⁅R.incl x, R.incl y⁆ = ⁅D (R.incl x), D (R.incl y)⁆ := by
      have hx : R.incl x ∈ harrisUnitaryRealForm (r + 1) I d := by
        change (x : M) + harrisArchimedeanInvolution (r + 1) I d (x : M) = 0
        rw [mem_harrisUnitaryLieModel_iff.mp x.property, add_neg_cancel]
      have hy : R.incl y ∈ harrisUnitaryRealForm (r + 1) I d := by
        change (y : M) + harrisArchimedeanInvolution (r + 1) I d (y : M) = 0
        rw [mem_harrisUnitaryLieModel_iff.mp y.property, add_neg_cancel]
      exact map_lie_of_tangents W τ hτ hW (isHarrisUnitaryTangent_realCurve hx)
        (isHarrisUnitaryTangent_realCurve hy) (continuous_harrisUnitaryRealCurve hx).continuousAt
    have hy (x : HarrisUnitaryLieModel (r + 1) I d) (y : L) :
        D ⁅R.incl x, y⁆ = ⁅D (R.incl x), D y⁆ := by
      conv_lhs => rw [← R.incl_re_add_I_smul_incl_im y]
      simp only [lie_add, lie_smul, map_add, map_smul, h]
      rw [← lie_smul, ← lie_add, ← map_smul D, ← map_add D, R.incl_re_add_I_smul_incl_im]
    rw [← R.incl_re_add_I_smul_incl_im X]
    simp only [map_add, map_smul, add_lie, smul_lie, hy]
    rw [← smul_lie, ← add_lie]

end Langlands.Shimura
