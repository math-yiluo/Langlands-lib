import Langlands.Geometry.Manifold.LinearLieGroup.ProductHaarMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Haar measure in a smooth chart: the left-trivialized Jacobian

For a linear Lie group `G ⊆ 𝔸ˣ` with Lie algebra `𝔤` (`IsExpLieAlgebra G 𝔤`), a basis `b` of `𝔤`
and a left Haar measure `μ`, the main result `IsExpLieAlgebra.exists_isChartDensity_leftJacobian`
says that every map `Ψ : ℝᵈ → G` which is `C¹` as a map into `𝔸` pulls `μ` back, locally, to the
density `κ · |det (leftJacobian b Ψ v)|`, where `leftJacobian b Ψ v` is the left-trivialized
derivative `w ↦ Ψ(v)⁻¹ · DΨ(v) w` in the coordinates of `b` and `κ > 0` depends only on `μ` and
`b`. Tangent vectors lie in the Lie algebra (`IsExpLieAlgebra.inv_mul_fderiv_mem`). -/

noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Manifold ContDiff Topology ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}

variable {d : ℕ}

/-- The left-trivialized derivative of `Ψ : ℝᵈ → G` at `v` in the coordinates of the basis `b`
of `𝔤`: `w ↦ b-coordinates of proj_𝔤 (Ψ(v)⁻¹ · DΨ(v) w)`, the derivative being taken in `𝔸`. -/
def leftJacobian (b : Module.Basis (Fin d) ℝ 𝔤) (Ψ : (Fin d → ℝ) → G) (v : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (b.equivFun.toContinuousLinearEquiv : 𝔤 →L[ℝ] (Fin d → ℝ)).comp
    ((subspaceProj 𝔤).comp ((ContinuousLinearMap.mul ℝ 𝔸 ((((Ψ v)⁻¹ : G) : 𝔸ˣ) : 𝔸)).comp
      (fderiv ℝ (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) v)))

omit [CompleteSpace 𝔸] in
/-- If `Ψ = g · Ξ ∘ φ` near `v` for a fixed `g`, `Ξ` is differentiable at `φ v` as a map into `𝔸`,
and `φ` is differentiable at `v`, then the left-trivialized derivative of `Ψ` at `v` is that of `Ξ`
at `φ v` composed with the derivative of `φ`. -/
theorem leftJacobian_eq_comp (b : Module.Basis (Fin d) ℝ 𝔤) {Ψ Ξ : (Fin d → ℝ) → G}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {v : Fin d → ℝ} (g : G)
    (hΨ : ∀ᶠ w in 𝓝 v, Ψ w = g * Ξ (φ w))
    (hΞ : DifferentiableAt ℝ (fun w => ((Ξ w : 𝔸ˣ) : 𝔸)) (φ v))
    (hφ : DifferentiableAt ℝ φ v) :
    leftJacobian b Ψ v = (leftJacobian b Ξ (φ v)).comp (fderiv ℝ φ v) := by
  have hv : Ψ v = g * Ξ (φ v) := hΨ.self_of_nhds
  have hval : (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) =ᶠ[𝓝 v]
      (fun w => ((g : 𝔸ˣ) : 𝔸) * ((Ξ (φ w) : 𝔸ˣ) : 𝔸)) :=
    hΨ.mono fun w hw => by simp only [hw, Subgroup.coe_mul, Units.val_mul]
  have hd : fderiv ℝ (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) v =
      ((g : 𝔸ˣ) : 𝔸) • ((fderiv ℝ (fun w => ((Ξ w : 𝔸ˣ) : 𝔸)) (φ v)).comp (fderiv ℝ φ v)) := by
    rw [hval.fderiv_eq]
    exact ((hΞ.hasFDerivAt.comp v hφ.hasFDerivAt).const_mul _).fderiv
  ext w
  simp only [leftJacobian, hd, hv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.mul_apply', _root_.smul_apply, smul_eq_mul, mul_inv_rev,
    Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- `Ψ` pulls a measure `μ` on `M` back to the density `δ` on `V`: for every measurable `S ⊆ V`
on which `Ψ` is injective, `μ (Ψ '' S) = ∫⁻ v in S, ENNReal.ofReal (δ v)` (only the positive part
of `δ` matters). -/
def IsChartDensity {M : Type*} [MeasurableSpace M] (μ : Measure M) (Ψ : (Fin d → ℝ) → M)
    (V : Set (Fin d → ℝ)) (δ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ S ⊆ V, MeasurableSet S → InjOn Ψ S → μ (Ψ '' S) = ∫⁻ v in S, ENNReal.ofReal (δ v)

namespace IsChartDensity

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {Ψ Ψ' : (Fin d → ℝ) → M}
  {V V' : Set (Fin d → ℝ)} {δ δ' : (Fin d → ℝ) → ℝ}

/-- A chart density restricts to smaller sets. -/
theorem mono (hΨ : IsChartDensity μ Ψ V δ) (hV : V' ⊆ V) : IsChartDensity μ Ψ V' δ :=
  fun S hS => hΨ S (hS.trans hV)

/-- A chart density may be changed to one that agrees with it on the chart domain. -/
theorem congr_density (hΨ : IsChartDensity μ Ψ V δ) (he : EqOn δ δ' V) :
    IsChartDensity μ Ψ V δ' := by
  intro S hS hSm hinj
  rw [hΨ S hS hSm hinj]
  exact setLIntegral_congr_fun hSm fun v hv => by rw [he (hS hv)]

/-- A chart density is one for every map agreeing with the chart on its domain. -/
theorem congr_map (hΨ : IsChartDensity μ Ψ V δ) (he : EqOn Ψ Ψ' V) :
    IsChartDensity μ Ψ' V δ := by
  intro S hS hSm hinj
  have he' : EqOn Ψ Ψ' S := he.mono hS
  rw [← he'.image_eq]
  exact hΨ S hS hSm (hinj.congr he'.symm)

/-- For a left-invariant measure, left translates of a chart have the same density. -/
theorem mul_left [Group M] [MeasurableMul M] [μ.IsMulLeftInvariant]
    (hΨ : IsChartDensity μ Ψ V δ) (g : M) : IsChartDensity μ (fun v => g * Ψ v) V δ := by
  intro S hS hSm hinj
  have hinj' : InjOn Ψ S := fun x hx y hy hxy => hinj hx hy (by simp only [hxy])
  have himg : (fun v => g * Ψ v) '' S = (fun x => g⁻¹ * x) ⁻¹' (Ψ '' S) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by simp⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, hv, by simp only [hx, mul_inv_cancel_left]⟩
  rw [himg, measure_preimage_mul, hΨ S hS hSm hinj']

/-- Reparametrization: if `Ψ` has density `δ` on `V` and `φ` maps `V'` into `V` with
derivative `φ'`, then `Ψ ∘ φ` has density `δ ∘ φ · |det φ'|` on `V'`. -/
theorem comp (hΨ : IsChartDensity μ Ψ V δ)
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {φ' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hφ : ∀ v ∈ V', HasFDerivAt φ (φ' v) v) (hmaps : MapsTo φ V' V) :
    IsChartDensity μ (Ψ ∘ φ) V' (fun v => δ (φ v) * |(φ' v).det|) := by
  intro S hS hSm hinj
  have hφS : InjOn φ S := hinj.of_comp
  have hΨS : InjOn Ψ (φ '' S) := hinj.image_of_comp
  have hder : ∀ x ∈ S, HasFDerivWithinAt φ (φ' x) S x :=
    fun x hx => (hφ x (hS hx)).hasFDerivWithinAt
  have hm : MeasurableSet (φ '' S) := measurable_image_of_fderivWithin hSm hder hφS
  rw [image_comp, hΨ _ (by rintro _ ⟨x, hx, rfl⟩; exact hmaps (hS hx)) hm hΨS,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hder hφS]
  refine setLIntegral_congr_fun hSm fun v hv => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

/-- Two continuous nonnegative densities of the same injective chart on an open set agree. -/
theorem eqOn (h₁ : IsChartDensity μ Ψ V δ) (h₂ : IsChartDensity μ Ψ V δ') (hV : IsOpen V)
    (hinj : InjOn Ψ V) (hc₁ : ContinuousOn δ V) (hc₂ : ContinuousOn δ' V)
    (hn₁ : ∀ v ∈ V, 0 ≤ δ v) (hn₂ : ∀ v ∈ V, 0 ≤ δ' v) : EqOn δ δ' V := by
  have hae : (fun v => ENNReal.ofReal (δ v)) =ᵐ[volume.restrict V]
      (fun v => ENNReal.ofReal (δ' v)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((ENNReal.continuous_ofReal.comp_continuousOn hc₁).aemeasurable hV.measurableSet)
      ((ENNReal.continuous_ofReal.comp_continuousOn hc₂).aemeasurable hV.measurableSet) ?_
    intro s hs _
    rw [Measure.restrict_restrict hs,
      ← h₁ _ inter_subset_right (hs.inter hV.measurableSet) (hinj.mono inter_subset_right),
      ← h₂ _ inter_subset_right (hs.inter hV.measurableSet) (hinj.mono inter_subset_right)]
  have he := eqOn_open_of_ae_eq hae hV (ENNReal.continuous_ofReal.comp_continuousOn hc₁)
    (ENNReal.continuous_ofReal.comp_continuousOn hc₂)
  intro v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (hn₁ v hv) (hn₂ v hv)).1 (he hv)

end IsChartDensity

/-- The determinant of a composition of endomorphisms of `ℝᵈ`. -/
theorem det_comp_clm {A B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) B

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

/-- A function on `G` smooth for the exponential charts at the value `F v`, composed with a map `F`
into `G` which is smooth at `v` as a map into `𝔸`, is smooth at `v`. -/
theorem contDiffAt_comp_of_val {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : G → F} {Φ : E → G} {v : E}
    (hf : ContDiffAt ℝ n (fun Y : 𝔤 => f (Φ v * h.expG Y)) 0)
    (hΦ : ContDiffAt ℝ n (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v) : ContDiffAt ℝ n (f ∘ Φ) v := by
  let := h.chartedSpace
  have h1 : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, F) n f (Φ v) := h.contMDiffAt_iff_expG.2 hf
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔤) n Φ v := h.contMDiffAt_of_val hΦ.contMDiffAt
  exact (h1.comp v h2).contDiffAt

/-- The left-trivialized derivative of the coordinates of the second kind at `0` is the
identity. -/
theorem leftJacobian_prodExp_zero (b : Module.Basis (Fin d) ℝ 𝔤) :
    leftJacobian b (h.prodExp ⇑b) 0 = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have hval : (fun w => ((h.prodExp (⇑b) w : 𝔸ˣ) : 𝔸)) = prodExpVal (fun i => (b i : 𝔸)) :=
    funext (h.val_prodExp _)
  have hP0 : h.prodExp (⇑b) 0 = 1 :=
    Subtype.ext (Units.ext (by rw [h.val_prodExp, prodExpVal_zero]; rfl))
  ext t : 1
  simp only [leftJacobian, hval, (hasFDerivAt_prodExpVal_zero _).fderiv, hP0, inv_one,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    OneMemClass.coe_one, Units.val_one, one_mul, ContinuousLinearMap.id_apply]
  have hs : (∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (b i : 𝔸)) t =
      ((b.equivFun.symm t : 𝔤) : 𝔸) := by
    simp [Module.Basis.equivFun_symm_apply]
  rw [hs, subspaceProj_coe]
  exact b.equivFun.apply_symm_apply t

omit [FiniteDimensional ℝ 𝔸] in
/-- The coordinates of the second kind send `0` to `1`. -/
theorem prodExp_zero (X : Fin d → 𝔤) : h.prodExp X 0 = 1 :=
  Subtype.ext (Units.ext (by rw [h.val_prodExp, prodExpVal_zero]; rfl))

omit [FiniteDimensional ℝ 𝔸] in
/-- The coordinates of the second kind are smooth as a map into `𝔸`. -/
theorem contDiff_val_prodExp (X : Fin d → 𝔤) :
    ContDiff ℝ ∞ (fun w => ((h.prodExp X w : 𝔸ˣ) : 𝔸)) := by
  have : (fun w => ((h.prodExp X w : 𝔸ˣ) : 𝔸)) = prodExpVal (fun i => (X i : 𝔸)) :=
    funext (h.val_prodExp _)
  rw [this]
  exact contDiff_prodExpVal _

include h in
/-- **Tangent vectors lie in the Lie algebra.** If `Ψ : E → G` is differentiable at `v` as a map
into `𝔸`, then `Ψ(v)⁻¹ · DΨ(v) w ∈ 𝔤` for every `w`. -/
theorem inv_mul_fderiv_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → G}
    {v : E} (hΨ : DifferentiableAt ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v) (w : E) :
    ((((Ψ v)⁻¹ : G) : 𝔸ˣ) : 𝔸) * fderiv ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v w ∈ 𝔤 := by
  set a : 𝔸 := ((((Ψ v)⁻¹ : G) : 𝔸ˣ) : 𝔸) with ha
  set F : E → 𝔸 := fun u => a * ((Ψ u : 𝔸ˣ) : 𝔸) with hF
  have hFv : F v = 1 := by
    simp only [hF, ha, Subgroup.coe_inv, Units.inv_mul]
  have hFd : HasFDerivAt F (a • fderiv ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v) v :=
    hΨ.hasFDerivAt.const_mul a
  have hFG : ∀ u, F u = (((Ψ v)⁻¹ * Ψ u : G) : 𝔸ˣ) := fun u => by
    simp only [hF, ha, Subgroup.coe_mul, Units.val_mul]
  have hnear : ∀ᶠ u in 𝓝 v, F u ∈ h.nhdOne := by
    have : ContinuousAt F v := hFd.continuousAt
    exact this.preimage_mem_nhds (h.isOpen_nhdOne.mem_nhds (hFv ▸ h.one_mem_nhdOne))
  set Y : E → 𝔸 := fun u => (expPartialHomeomorph 𝔸).symm (F u) with hY
  have hYd : HasFDerivAt Y ((1 : 𝔸 →L[ℝ] 𝔸).comp
      (a • fderiv ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v)) v := by
    have h1 := hasFDerivAt_expSymm_one (𝔸 := 𝔸)
    rw [← hFv] at h1
    exact h1.comp v hFd
  set q : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.id ℝ 𝔸 - 𝔤.subtypeL.comp (subspaceProj 𝔤) with hq
  have hqY : (fun u => q (Y u)) =ᶠ[𝓝 v] fun _ => 0 := by
    refine hnear.mono fun u hu => ?_
    have hmem : Y u ∈ 𝔤 := by
      simp only [hY]
      rw [hFG u] at hu ⊢
      exact h.symm_mem_lie hu
    simp only [hq, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply,
      subspaceProj_of_mem hmem, sub_self]
  have hd0 : q.comp ((1 : 𝔸 →L[ℝ] 𝔸).comp (a • fderiv ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v)) = 0 :=
    (q.hasFDerivAt.comp v hYd).unique ((hasFDerivAt_const 0 v).congr_of_eventuallyEq hqY)
  have hw := congrArg (fun L => L w) hd0
  simp only [hq, ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, one_apply_eq_self, Submodule.subtypeL_apply,
    zero_apply, sub_eq_zero, _root_.smul_apply, smul_eq_mul]
    at hw
  rw [hw]
  exact (subspaceProj 𝔤 _).2

include h in
/-- The left-trivialized Jacobian recovers `Ψ(v)⁻¹ · DΨ(v) w` itself. -/
theorem coe_leftJacobian (b : Module.Basis (Fin d) ℝ 𝔤) {Ψ : (Fin d → ℝ) → G}
    {v : Fin d → ℝ} (hΨ : DifferentiableAt ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v) (w : Fin d → ℝ) :
    ((b.equivFun.symm (leftJacobian b Ψ v w) : 𝔤) : 𝔸) =
      ((((Ψ v)⁻¹ : G) : 𝔸ˣ) : 𝔸) * fderiv ℝ (fun u => ((Ψ u : 𝔸ˣ) : 𝔸)) v w := by
  simp only [leftJacobian, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.mul_apply']
  rw [show ∀ X : 𝔤, b.equivFun.symm
      ((b.equivFun.toContinuousLinearEquiv : 𝔤 →L[ℝ] (Fin d → ℝ)) X) = X from
    fun X => b.equivFun.symm_apply_apply X]
  exact subspaceProj_of_mem (h.inv_mul_fderiv_mem hΨ w)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

/-- The coordinates of the second kind near `0`: a radius `r > 0`, a local inverse `c` of `P` defined
on an open `W` containing the image of the ball `ball 0 r` (`c ∘ P = id` on the ball, `P ∘ c = id`
on `W`), smooth in the exponential charts at every point of `W`, the openness of the image of the
ball, and a continuous density `ρ`, positive on the ball, with which the Haar measure of the image
of every measurable subset of the ball is computed. -/
theorem exists_isChartDensity_prodExp (b : Module.Basis (Fin d) ℝ 𝔤) :
    ∃ (r : ℝ) (ρ : (Fin d → ℝ) → ℝ) (c : G → (Fin d → ℝ)) (W : Set G), 0 < r ∧
      Continuous ρ ∧ (∀ z ∈ ball (0 : Fin d → ℝ) r, 0 < ρ z) ∧ IsOpen W ∧
      (∀ z ∈ ball (0 : Fin d → ℝ) r, h.prodExp (⇑b) z ∈ W ∧ c (h.prodExp (⇑b) z) = z) ∧
      (∀ y ∈ W, h.prodExp (⇑b) (c y) = y) ∧
      (∀ g ∈ W, ContDiffAt ℝ ∞ (fun Y : 𝔤 => c (g * h.expG Y)) 0) ∧
      IsOpen (h.prodExp (⇑b) '' ball 0 r) ∧
      IsChartDensity μ (h.prodExp (⇑b)) (ball 0 r) ρ := by
  let : ChartedSpace 𝔤 G := h.chartedSpace
  obtain ⟨r₁, -, c, W, hr₁, -, -, hW, hleft, hright, hc, -⟩ := h.exists_haar_density_prodExp μ b
  obtain ⟨r₂, ρ, hr₂, hρ, hρpos, hmeas⟩ := h.exists_prodExp_measure_real μ b
  set P := h.prodExp (⇑b) with hP
  set r := min r₁ r₂ / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hrr : closedBall (0 : Fin d → ℝ) r ⊆ ball 0 r₁ ∩ ball 0 r₂ := by
    exact (closedBall_subset_ball (half_lt_self (lt_min hr₁ hr₂))).trans
      (subset_inter (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_right _ _)))
  set B := ball (0 : Fin d → ℝ) r with hB
  have hB₁ : B ⊆ ball 0 r₁ := fun z hz => (hrr (ball_subset_closedBall hz)).1
  have hB₂ : B ⊆ ball 0 r₂ := fun z hz => (hrr (ball_subset_closedBall hz)).2
  have hcW : ContinuousOn c W := by
    intro y hy
    have hc' : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, Fin d → ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) c y := by
      rw [h.contMDiffAt_iff_expG]
      exact hc y hy
    exact hc'.continuousAt.continuousWithinAt
  have hPB : IsOpen (P '' B) := (hmeas B isOpen_ball hB₂).1
  have hPBW : P '' B ⊆ W := by rintro _ ⟨z, hz, rfl⟩; exact (hleft z (hB₁ hz)).1
  -- the image of `U ∩ B` is the part of `P '' B` where `c` lies in `U`
  have himage : ∀ U : Set (Fin d → ℝ), c ⁻¹' U ∩ P '' B = P '' (U ∩ B) := by
    intro U
    ext y
    constructor
    · rintro ⟨hcy, z, hz, rfl⟩
      refine ⟨z, ⟨?_, hz⟩, rfl⟩
      rw [mem_preimage, (hleft z (hB₁ hz)).2] at hcy
      exact hcy
    · rintro ⟨z, ⟨hzU, hzB⟩, rfl⟩
      refine ⟨?_, z, hzB, rfl⟩
      rw [mem_preimage, (hleft z (hB₁ hzB)).2]
      exact hzU
  have hfinB : μ (P '' closedBall 0 r) < ⊤ :=
    ((isCompact_closedBall _ _).image (h.continuous_prodExp _)).measure_lt_top
  have hopen : ∀ U : Set (Fin d → ℝ), IsOpen U →
      μ (P '' (U ∩ B)) = ∫⁻ z in U ∩ B, ENNReal.ofReal (ρ z) := by
    intro U hU
    have hUB : U ∩ B ⊆ ball 0 r₂ := inter_subset_right.trans hB₂
    have hfin : μ (P '' (U ∩ B)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (image_mono (inter_subset_right.trans
        ball_subset_closedBall))) hfinB).ne
    rw [← ofReal_measureReal hfin, (hmeas _ (hU.inter isOpen_ball) hUB).2]
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · refine (hρ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        (inter_subset_right.trans ball_subset_closedBall)
    · refine (ae_restrict_iff' ((hU.inter isOpen_ball).measurableSet)).2
        (Eventually.of_forall fun z hz => (hρpos z (hB₂ hz.2)).le)
  have hcm : AEMeasurable c (μ.restrict (P '' B)) :=
    (hcW.mono hPBW).aemeasurable hPB.measurableSet
  have : IsFiniteMeasure (μ.restrict (P '' B)) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono (image_mono
      ball_subset_closedBall)) hfinB).ne
  have hmeq : Measure.map c (μ.restrict (P '' B)) =
      (volume.withDensity fun z => ENNReal.ofReal (ρ z)).restrict B := by
    have hgen : (inferInstance : MeasurableSpace (Fin d → ℝ)) =
        MeasurableSpace.generateFrom {U | IsOpen U} := by
      rw [BorelSpace.measurable_eq (α := Fin d → ℝ)]
      rfl
    refine ext_of_generate_finite _ hgen isPiSystem_isOpen (fun U (hU : IsOpen U) => ?_) ?_
    · rw [Measure.map_apply_of_aemeasurable hcm hU.measurableSet,
        Measure.restrict_apply' hPB.measurableSet, himage, hopen U hU,
        Measure.restrict_apply hU.measurableSet,
        withDensity_apply _ (hU.measurableSet.inter isOpen_ball.measurableSet)]
    · rw [Measure.map_apply_of_aemeasurable hcm MeasurableSet.univ,
        Measure.restrict_apply' hPB.measurableSet, preimage_univ, univ_inter,
        Measure.restrict_apply MeasurableSet.univ, univ_inter,
        withDensity_apply _ isOpen_ball.measurableSet]
      have := hopen univ isOpen_univ
      rwa [univ_inter] at this
  refine ⟨r, ρ, c, W, hr0, hρ.continuous, fun z hz => hρpos z (hB₂ hz), hW,
    fun z hz => hleft z (hB₁ hz), hright, hc, hPB, ?_⟩
  intro S hS hSm _
  have e1 : P '' S = c ⁻¹' S ∩ P '' B := by
    rw [himage, inter_eq_left.2 hS]
  rw [e1, ← Measure.restrict_apply' hPB.measurableSet,
    ← Measure.map_apply_of_aemeasurable hcm hSm, hmeq, Measure.restrict_apply hSm,
    withDensity_apply _ (hSm.inter isOpen_ball.measurableSet), inter_eq_left.2 hS]

/-- Let `B = ball 0 r` and `P = h.prodExp ⇑b`. Let `ρ : ℝᵈ → ℝ` be continuous on all of `ℝᵈ` and
positive on `B`, and let `P '' B` be open. Let `W` be any set of `G` containing `P '' B` and let
`c : G → ℝᵈ` satisfy `c ∘ P = id` on `B` and `P ∘ c = id` on `W`, with `c` smooth in the
exponential charts at every point of `W` (`Y ↦ c (g * expG Y)` is `C^∞` at `0` for `g ∈ W`).
If `P` pulls `μ` back to `ρ` on `B` (`IsChartDensity μ P B ρ`), then, by left invariance,
`ρ z = ρ 0 · |det (leftJacobian b P z)|` for every `z ∈ B`. -/
theorem density_eq_leftJacobian_prodExp (b : Module.Basis (Fin d) ℝ 𝔤) {r : ℝ}
    {ρ : (Fin d → ℝ) → ℝ} {c : G → (Fin d → ℝ)} {W : Set G}
    (hρ : Continuous ρ) (hρpos : ∀ z ∈ ball (0 : Fin d → ℝ) r, 0 < ρ z)
    (hleft : ∀ z ∈ ball (0 : Fin d → ℝ) r, h.prodExp (⇑b) z ∈ W ∧ c (h.prodExp (⇑b) z) = z)
    (hright : ∀ y ∈ W, h.prodExp (⇑b) (c y) = y)
    (hc : ∀ g ∈ W, ContDiffAt ℝ ∞ (fun Y : 𝔤 => c (g * h.expG Y)) 0)
    (hPB : IsOpen (h.prodExp (⇑b) '' ball 0 r))
    (hμ : IsChartDensity μ (h.prodExp (⇑b)) (ball 0 r) ρ) {z : Fin d → ℝ}
    (hz : z ∈ ball (0 : Fin d → ℝ) r) :
    ρ z = ρ 0 * |(leftJacobian b (h.prodExp ⇑b) z).det| := by
  set P := h.prodExp (⇑b) with hP
  set B := ball (0 : Fin d → ℝ) r with hB
  have hPval : ContDiff ℝ ∞ (fun w => ((P w : 𝔸ˣ) : 𝔸)) := h.contDiff_val_prodExp _
  set Ψ : (Fin d → ℝ) → G := fun s => P z * P s with hΨ
  set l : (Fin d → ℝ) → (Fin d → ℝ) := fun s => c (Ψ s) with hl
  have hΨval : ContDiff ℝ ∞ (fun s => ((Ψ s : 𝔸ˣ) : 𝔸)) := by
    have : (fun s => ((Ψ s : 𝔸ˣ) : 𝔸)) = fun s => ((P z : 𝔸ˣ) : 𝔸) * ((P s : 𝔸ˣ) : 𝔸) := by
      funext s
      simp only [hΨ, Subgroup.coe_mul, Units.val_mul]
    rw [this]
    exact contDiff_const.mul hPval
  have hΨc : Continuous Ψ := continuous_const.mul (h.continuous_prodExp _)
  set U := B ∩ Ψ ⁻¹' (P '' B) with hU
  have hUo : IsOpen U := isOpen_ball.inter (hPB.preimage hΨc)
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  have hΨ0 : Ψ 0 = P z := by simp only [hΨ, hP, h.prodExp_zero, mul_one]
  have h0U : (0 : Fin d → ℝ) ∈ U := ⟨mem_ball_self hr, by rw [mem_preimage, hΨ0]; exact ⟨z, hz, rfl⟩⟩
  have hUW : ∀ s ∈ U, Ψ s ∈ W := by
    rintro s ⟨-, y, hy, hys⟩
    rw [← hys]
    exact (hleft y hy).1
  have hlB : MapsTo l U B := by
    rintro s ⟨-, y, hy, hys⟩
    simp only [hl]
    rw [← hys, (hleft y hy).2]
    exact hy
  have hPl : EqOn (P ∘ l) Ψ U := fun s hs => hright _ (hUW s hs)
  have hlsmooth : ∀ s ∈ U, ContDiffAt ℝ ∞ l s := fun s hs =>
    h.contDiffAt_comp_of_val (f := c) (Φ := Ψ) (hc _ (hUW s hs)) hΨval.contDiffAt
  have hl0 : l 0 = z := by simp only [hl, hΨ0]; exact (hleft z hz).2
  have hinj : InjOn Ψ U := by
    intro s hs t ht hst
    have hst' : P s = P t := mul_left_cancel hst
    rw [← (hleft s hs.1).2, ← (hleft t ht.1).2, hst']
  have hd1 : IsChartDensity μ Ψ U ρ := (hμ.mul_left (P z)).mono inter_subset_left
  have hd2 : IsChartDensity μ Ψ U (fun s => ρ (l s) * |(fderiv ℝ l s).det|) :=
    (hμ.comp (fun s hs => ((hlsmooth s hs).differentiableAt (by simp)).hasFDerivAt)
      hlB).congr_map hPl
  have hlc : ContinuousOn l U := fun s hs => (hlsmooth s hs).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun s => fderiv ℝ l s) U :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (f := l)
      (fun s hs => (hlsmooth s hs).contDiffWithinAt) hUo (by simp)
  have heq := hd1.eqOn hd2 hUo hinj hρ.continuousOn
    ((hρ.comp_continuousOn hlc).mul
      ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn hfc))
    (fun s hs => (hρpos s hs.1).le)
    (fun s hs => mul_nonneg (hρpos _ (hlB hs)).le (abs_nonneg _)) h0U
  simp only [hl0] at heq
  -- the chain rule at `0`, computed in two ways
  have hJ1 : leftJacobian b Ψ 0 = (leftJacobian b P (l 0)).comp (fderiv ℝ l 0) :=
    leftJacobian_eq_comp (Ψ := Ψ) (Ξ := P) (φ := l) b 1
      (Filter.mem_of_superset (hUo.mem_nhds h0U) fun s hs => by
        show Ψ s = 1 * P (l s)
        rw [one_mul]
        exact (hPl hs).symm)
      ((hPval.differentiable (by simp)) _) ((hlsmooth 0 h0U).differentiableAt (by simp))
  have hJ2 : leftJacobian b Ψ 0 = (leftJacobian b P ((fun s => s) 0)).comp
      (fderiv ℝ (fun s => s) 0) :=
    leftJacobian_eq_comp (Ψ := Ψ) (Ξ := P) (φ := fun s => s) b (P z) (Eventually.of_forall fun s => rfl)
      ((hPval.differentiable (by simp)) _) differentiableAt_id
  rw [fderiv_fun_id, h.leftJacobian_prodExp_zero, ContinuousLinearMap.id_comp] at hJ2
  rw [hl0] at hJ1
  have hdet : (leftJacobian b P z).det * (fderiv ℝ l 0).det = 1 := by
    rw [← det_comp_clm, ← hJ1, hJ2]
    exact LinearMap.det_id
  rw [heq, mul_assoc, ← abs_mul, mul_comm (fderiv ℝ l 0).det, hdet, abs_one, mul_one]

include h in
/-- **Haar measure in a `C¹` chart.** There is a constant `κ > 0` such that every map `Ψ` into
`G` which is `C¹` as a map into `𝔸` on an open set `V` pulls the Haar measure back, near each
point of `V`, to the density `κ · |det L_Ψ|` of the left-trivialized Jacobian. -/
theorem exists_isChartDensity_leftJacobian (b : Module.Basis (Fin d) ℝ 𝔤) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Ψ : (Fin d → ℝ) → G) (V : Set (Fin d → ℝ)), IsOpen V →
      ContDiffOn ℝ 1 (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) V → ∀ v₀ ∈ V, ∃ V' ⊆ V, IsOpen V' ∧ v₀ ∈ V' ∧
        IsChartDensity μ Ψ V' (fun v => κ * |(leftJacobian b Ψ v).det|) := by
  obtain ⟨r, ρ, c, W, hr, hρ, hρpos, hW, hleft, hright, hc, hPB, hμ⟩ :=
    h.exists_isChartDensity_prodExp μ b
  set P := h.prodExp (⇑b) with hP
  set B := ball (0 : Fin d → ℝ) r with hB
  have hPval : ContDiff ℝ ∞ (fun w => ((P w : 𝔸ˣ) : 𝔸)) := h.contDiff_val_prodExp _
  refine ⟨ρ 0, hρpos 0 (mem_ball_self hr), fun Ψ V hV hΨ v₀ hv₀ => ?_⟩
  let := h.chartedSpace
  set g₀ := Ψ v₀ with hg₀
  set F : (Fin d → ℝ) → G := fun v => g₀⁻¹ * Ψ v with hF
  set φ : (Fin d → ℝ) → (Fin d → ℝ) := fun v => c (F v) with hφ
  have hΨat : ∀ v ∈ V, ContDiffAt ℝ 1 (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) v :=
    fun v hv => hΨ.contDiffAt (hV.mem_nhds hv)
  have hFval : ∀ v ∈ V, ContDiffAt ℝ 1 (fun w => ((F w : 𝔸ˣ) : 𝔸)) v := by
    intro v hv
    have : (fun w => ((F w : 𝔸ˣ) : 𝔸)) = fun w => (((g₀⁻¹ : G) : 𝔸ˣ) : 𝔸) * ((Ψ w : 𝔸ˣ) : 𝔸) := by
      funext w
      simp only [hF, Subgroup.coe_mul, Units.val_mul]
    rw [this]
    exact contDiffAt_const.mul (hΨat v hv)
  have hFc : ContinuousOn F V := fun v hv =>
    (h.contMDiffAt_of_val (hFval v hv).contMDiffAt).continuousAt.continuousWithinAt
  set V' := V ∩ F ⁻¹' (P '' B) with hV'
  have hV'o : IsOpen V' := hFc.isOpen_inter_preimage hV hPB
  have hFv₀ : F v₀ = P 0 := by simp only [hF, hg₀, inv_mul_cancel, hP, h.prodExp_zero]
  have hv₀' : v₀ ∈ V' := ⟨hv₀, by rw [mem_preimage, hFv₀]; exact ⟨0, mem_ball_self hr, rfl⟩⟩
  have hFW : ∀ v ∈ V', F v ∈ W := by
    rintro v ⟨-, y, hy, hyv⟩
    rw [← hyv]
    exact (hleft y hy).1
  have hφB : MapsTo φ V' B := by
    rintro v ⟨-, y, hy, hyv⟩
    simp only [hφ]
    rw [← hyv, (hleft y hy).2]
    exact hy
  have hφsmooth : ∀ v ∈ V', ContDiffAt ℝ 1 φ v := fun v hv =>
    h.contDiffAt_comp_of_val (f := c) (Φ := F) ((hc _ (hFW v hv)).of_le (by simp))
      (hFval v hv.1)
  have hΨeq : ∀ v ∈ V', Ψ v = g₀ * P (φ v) := by
    intro v hv
    show Ψ v = g₀ * P (c (F v))
    rw [hright _ (hFW v hv)]
    exact (mul_inv_cancel_left g₀ (Ψ v)).symm
  have hd : IsChartDensity μ Ψ V' (fun v => ρ (φ v) * |(fderiv ℝ φ v).det|) :=
    ((hμ.comp (fun v hv => ((hφsmooth v hv).differentiableAt one_ne_zero).hasFDerivAt)
      hφB).mul_left g₀).congr_map fun v hv => (hΨeq v hv).symm
  refine ⟨V', inter_subset_left, hV'o, hv₀', hd.congr_density fun v hv => ?_⟩
  have hJ : leftJacobian b Ψ v = (leftJacobian b P (φ v)).comp (fderiv ℝ φ v) :=
    leftJacobian_eq_comp b g₀
      (Filter.mem_of_superset (hV'o.mem_nhds hv) fun w hw => hΨeq w hw)
      ((hPval.differentiable (by simp)) _) ((hφsmooth v hv).differentiableAt one_ne_zero)
  simp only
  rw [hJ, det_comp_clm, abs_mul, ← mul_assoc,
    ← h.density_eq_leftJacobian_prodExp μ b hρ hρpos hleft hright hc hPB hμ (hφB hv)]

end IsExpLieAlgebra

end Langlands.LinearLieGroup
