import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback
import Langlands.Geometry.Manifold.LinearLieGroup.SemisimpleConjugationCoordinates

/-! # The Jacobian of the conjugation map -/

noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

set_option autoImplicit false

namespace Langlands.LinearLieGroup

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Determinant of a map that is the identity on `W` and factors through `S` modulo `W`. -/
theorem det_sliceMap (W : Submodule ℝ V) (p a S : V →ₗ[ℝ] V) (hpW : ∀ v, p v ∈ W)
    (hp : ∀ w ∈ W, p w = w) (ha : ∀ w ∈ W, a w = 0) (hS : W ≤ W.comap S) :
    LinearMap.det (S ∘ₗ a + p) = LinearMap.det (W.mapQ W S hS) * LinearMap.det (a + p) := by
  have hfix : ∀ c : V →ₗ[ℝ] V, (∀ w ∈ W, c w = 0) → ∀ w ∈ W, (c + p) w = w := by
    intro c hc w hw
    rw [LinearMap.add_apply, hc w hw, hp w hw, zero_add]
  have hSa : ∀ w ∈ W, (S ∘ₗ a) w = 0 := fun w hw => by
    rw [LinearMap.comp_apply, ha w hw, map_zero]
  have hΘ : W ≤ W.comap (a + p) := fun w hw => by
    show (a + p) w ∈ W
    rw [hfix a ha w hw]
    exact hw
  have hΨ : W ≤ W.comap (S ∘ₗ a + p) := fun w hw => by
    show (S ∘ₗ a + p) w ∈ W
    rw [hfix _ hSa w hw]
    exact hw
  have hrΘ : (a + p).restrict hΘ = LinearMap.id := by
    ext ⟨w, hw⟩
    simp only [LinearMap.restrict_apply, LinearMap.id_apply]
    exact congrArg Subtype.val (Subtype.ext (hfix a ha w hw) : (⟨(a + p) w, hΘ hw⟩ : W) = ⟨w, hw⟩)
  have hrΨ : (S ∘ₗ a + p).restrict hΨ = LinearMap.id := by
    ext ⟨w, hw⟩
    simp only [LinearMap.restrict_apply, LinearMap.id_apply]
    exact congrArg Subtype.val
      (Subtype.ext (hfix _ hSa w hw) : (⟨(S ∘ₗ a + p) w, hΨ hw⟩ : W) = ⟨w, hw⟩)
  have hq : W.mapQ W (S ∘ₗ a + p) hΨ = (W.mapQ W S hS) ∘ₗ (W.mapQ W (a + p) hΘ) := by
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [Submodule.Quotient.eq]
    have : (S ∘ₗ a + p) v - S ((a + p) v) = p v - S (p v) := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      abel
    rw [this]
    exact W.sub_mem (hpW v) (hS (hpW v))
  rw [LinearMap.det_eq_det_mul_det W _ hΨ, LinearMap.det_eq_det_mul_det W _ hΘ, hrΨ, hrΘ, hq,
    LinearMap.det_comp, LinearMap.det_id, one_mul, one_mul]

end LinearAlgebra

section LeftDeriv

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The left-trivialized derivative `w ↦ Φ(v)⁻¹ · DΦ(v) w` of a map into `𝔸ˣ`, the derivative
being taken in `𝔸`. -/
def leftDeriv (Φ : E → 𝔸ˣ) (v : E) : E →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸)).comp
    (fderiv ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v)

omit [CompleteSpace 𝔸] in
theorem leftDeriv_apply (Φ : E → 𝔸ˣ) (v w : E) :
    leftDeriv Φ v w = (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸) * fderiv ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v w :=
  rfl

omit [CompleteSpace 𝔸] in
/-- The left-trivialized derivative of a product. -/
theorem leftDeriv_mul {Φ₁ Φ₂ : E → 𝔸ˣ} {v : E}
    (h₁ : DifferentiableAt ℝ (fun w => ((Φ₁ w : 𝔸ˣ) : 𝔸)) v)
    (h₂ : DifferentiableAt ℝ (fun w => ((Φ₂ w : 𝔸ˣ) : 𝔸)) v) (x : E) :
    leftDeriv (fun w => Φ₁ w * Φ₂ w) v x =
      (((Φ₂ v)⁻¹ : 𝔸ˣ) : 𝔸) * leftDeriv Φ₁ v x * ((Φ₂ v : 𝔸ˣ) : 𝔸) + leftDeriv Φ₂ v x := by
  have hfun : (fun w => ((Φ₁ w * Φ₂ w : 𝔸ˣ) : 𝔸)) =
      fun w => ((Φ₁ w : 𝔸ˣ) : 𝔸) * ((Φ₂ w : 𝔸ˣ) : 𝔸) :=
    funext fun w => Units.val_mul _ _
  have hd : fderiv ℝ (fun w => ((Φ₁ w * Φ₂ w : 𝔸ˣ) : 𝔸)) v x =
      ((Φ₁ v : 𝔸ˣ) : 𝔸) * fderiv ℝ (fun w => ((Φ₂ w : 𝔸ˣ) : 𝔸)) v x +
        fderiv ℝ (fun w => ((Φ₁ w : 𝔸ˣ) : 𝔸)) v x * ((Φ₂ v : 𝔸ˣ) : 𝔸) := by
    rw [hfun, (h₁.hasFDerivAt.fun_mul' h₂.hasFDerivAt).fderiv]
    simp
  rw [leftDeriv_apply, leftDeriv_apply, leftDeriv_apply, hd, mul_inv_rev, Units.val_mul, mul_add]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  exact add_comm _ _

/-- The left-trivialized derivative of the pointwise inverse. -/
theorem leftDeriv_inv {Φ : E → 𝔸ˣ} {v : E}
    (hΦ : DifferentiableAt ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v) (x : E) :
    leftDeriv (fun w => (Φ w)⁻¹) v x =
      -(((Φ v : 𝔸ˣ) : 𝔸) * leftDeriv Φ v x * (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸)) := by
  have hval : (fun w => (((Φ w)⁻¹ : 𝔸ˣ) : 𝔸)) = fun w => Ring.inverse ((Φ w : 𝔸ˣ) : 𝔸) :=
    funext fun w => (Ring.inverse_unit (Φ w)).symm
  have hd : fderiv ℝ (fun w => (((Φ w)⁻¹ : 𝔸ˣ) : 𝔸)) v x =
      -((((Φ v)⁻¹ : 𝔸ˣ) : 𝔸) * fderiv ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v x *
        (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸)) := by
    have hinv : HasFDerivAt (fun w => Ring.inverse ((Φ w : 𝔸ˣ) : 𝔸))
        ((-ContinuousLinearMap.mulLeftRight ℝ 𝔸 (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸) (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸)).comp
          (fderiv ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v)) v :=
      by
        have hR : HasFDerivAt (Ring.inverse : 𝔸 → 𝔸)
            (-ContinuousLinearMap.mulLeftRight ℝ 𝔸 (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸) (((Φ v)⁻¹ : 𝔸ˣ) : 𝔸))
            ((Φ v : 𝔸ˣ) : 𝔸) :=
          hasFDerivAt_ringInverse (𝕜 := ℝ) (R := 𝔸) (Φ v)
        exact hR.comp v hΦ.hasFDerivAt
    rw [hval, hinv.fderiv]
    simp
  simp only [leftDeriv_apply, hd, inv_inv, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]

omit [CompleteSpace 𝔸] in
/-- The left-trivialized derivative of a constant map vanishes. -/
theorem leftDeriv_const (g : 𝔸ˣ) (v : E) : leftDeriv (fun _ : E => g) v = 0 := by
  ext x
  simp [leftDeriv_apply]

/-- For a linear map `L` with pairwise commuting values, the left-trivialized derivative of
`w ↦ exp (L w)` is `L`. -/
theorem leftDeriv_expUnit_of_commute (L : E →L[ℝ] 𝔸) (hL : ∀ x y, Commute (L x) (L y)) (v : E) :
    leftDeriv (fun w => expUnit 𝔸 (L w)) v = L := by
  have h0 : HasFDerivAt (fun y => exp (L y)) L 0 := by
    have hE : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
    exact (hE.comp 0 L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hfun : (fun w => ((expUnit 𝔸 (L w) : 𝔸ˣ) : 𝔸)) =
      fun w => exp (L v) * exp (L (w - v)) := by
    funext w
    rw [coe_expUnit, ← exp_add_of_commute' (hL v (w - v)), ← map_add, add_sub_cancel]
  have hv : HasFDerivAt (fun w => exp (L v) * exp (L (w - v))) (exp (L v) • L) v := by
    have h1 : HasFDerivAt (fun w : E => w - v) (ContinuousLinearMap.id ℝ E) v :=
      (hasFDerivAt_id v).sub_const v
    have h2 : HasFDerivAt (fun y => exp (L y)) L (v - v) := by rw [sub_self]; exact h0
    exact ((h2.comp (f := fun w : E => w - v) v h1).const_mul (exp (L v))).congr_fderiv (by ext; simp)
  ext x
  rw [leftDeriv_apply, hfun, hv.fderiv]
  simp only [smul_apply, smul_eq_mul, coe_expUnit_inv]
  rw [← mul_assoc, ← exp_add_of_commute' (Commute.neg_left (Commute.refl _)), neg_add_cancel,
    exp_zero, one_mul]

/-- The left-trivialized derivative of `w ↦ exp (L w)` for a continuous linear `L`. -/
theorem leftDeriv_expUnit_comp_apply (L : E →L[ℝ] 𝔸) (v x : E) :
    leftDeriv (fun w => expUnit 𝔸 (L w)) v x = exp (-L v) * fderiv ℝ exp (L v) (L x) := by
  rw [leftDeriv_apply]
  have hd : HasFDerivAt (fun w => ((expUnit 𝔸 (L w) : 𝔸ˣ) : 𝔸)) ((fderiv ℝ exp (L v)).comp L) v :=
    (((contDiff_exp 𝔸 (n := 1)).differentiable one_ne_zero (L v)).hasFDerivAt).comp v
      L.hasFDerivAt
  rw [hd.fderiv]
  rfl

theorem differentiableAt_expUnit_comp (L : E →L[ℝ] 𝔸) (v : E) :
    DifferentiableAt ℝ (fun w => ((expUnit 𝔸 (L w) : 𝔸ˣ) : 𝔸)) v :=
  ((contDiff_exp 𝔸 (n := 1)).differentiable one_ne_zero (L v)).comp v L.differentiableAt

/-- At `0`, the left-trivialized derivative of `w ↦ exp (L w)` is `L`. -/
theorem leftDeriv_expUnit_comp_zero (L : E →L[ℝ] 𝔸) :
    leftDeriv (fun w => expUnit 𝔸 (L w)) 0 = L := by
  ext x
  rw [leftDeriv_expUnit_comp_apply, map_zero, neg_zero, exp_zero, one_mul,
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).fderiv]
  rfl

end LeftDeriv

section ConjugationChart

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

omit [CompleteSpace 𝔸] in
theorem leftJacobian_apply_eq_leftDeriv (b : Module.Basis (Fin d) ℝ 𝔤) (Ψ : (Fin d → ℝ) → G)
    (v w : Fin d → ℝ) :
    leftJacobian b Ψ v w = b.equivFun (subspaceProj 𝔤 (leftDeriv (fun w => (Ψ w : 𝔸ˣ)) v w)) :=
  rfl

omit [CompleteSpace 𝔸] in
/-- If the left-trivialized derivative of `Ψ` at `v` is `T : 𝔤 → 𝔤` in the coordinates of `b`,
then `det (leftJacobian b Ψ v) = det T`. -/
theorem det_leftJacobian_of_eq (b : Module.Basis (Fin d) ℝ 𝔤) {Ψ : (Fin d → ℝ) → G}
    {v : Fin d → ℝ} (T : 𝔤 →ₗ[ℝ] 𝔤)
    (hT : ∀ w, leftDeriv (fun w => (Ψ w : 𝔸ˣ)) v w = ((T (b.equivFun.symm w) : 𝔤) : 𝔸)) :
    (leftJacobian b Ψ v).det = LinearMap.det T := by
  have hL : ((leftJacobian b Ψ v : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ T ∘ₗ (b.equivFun.symm : (Fin d → ℝ) →ₗ[ℝ] 𝔤) := by
    apply LinearMap.ext
    intro w
    simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [leftJacobian_apply_eq_leftDeriv, hT, subspaceProj_coe]
  rw [ContinuousLinearMap.det, hL, LinearMap.det_conj]

/-- The transverse coordinate `X = Z - p Z` of `v`, where `Z` is the vector with coordinates `v`
in the basis `b` and `p` is a projection onto a subspace of `𝔤`. -/
def sliceX (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) : (Fin d → ℝ) →ₗ[ℝ] 𝔤 :=
  (LinearMap.id - p) ∘ₗ (b.equivFun.symm : (Fin d → ℝ) →ₗ[ℝ] 𝔤)

/-- The coordinate `Y = p Z` of `v` along the image of the projection `p`. -/
def sliceY (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) : (Fin d → ℝ) →ₗ[ℝ] 𝔤 :=
  p ∘ₗ (b.equivFun.symm : (Fin d → ℝ) →ₗ[ℝ] 𝔤)

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem sliceX_add_sliceY (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (v : Fin d → ℝ) :
    sliceX b p v + sliceY b p v = b.equivFun.symm v :=
  sub_add_cancel _ _

/-- A linear map into `𝔤`, viewed as a continuous linear map into `𝔸`. -/
def ambientCLM (L : (Fin d → ℝ) →ₗ[ℝ] 𝔤) : (Fin d → ℝ) →L[ℝ] 𝔸 :=
  LinearMap.toContinuousLinearMap (𝔤.subtype ∘ₗ L)

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
@[simp] theorem ambientCLM_apply (L : (Fin d → ℝ) →ₗ[ℝ] 𝔤) (v : Fin d → ℝ) :
    ambientCLM L v = ((L v : 𝔤) : 𝔸) :=
  rfl

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

/-- The conjugation chart `v ↦ exp X · (u₀ · exp Y) · exp (-X)`, with `X = sliceX b p v` and
`Y = sliceY b p v` (the convention of `IsExpLieAlgebra.conjugationSlice`). -/
def conjugationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (u₀ : G)
    (v : Fin d → ℝ) : G :=
  h.expG (sliceX b p v) * (u₀ * h.expG (sliceY b p v)) * h.expG (-sliceX b p v)

/-- The translation chart `v ↦ exp Y · exp (-X)`. -/
def translationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (v : Fin d → ℝ) : G :=
  h.expG (sliceY b p v) * h.expG (-sliceX b p v)

omit [FiniteDimensional ℝ 𝔸] in
theorem coe_expG_eq (X : 𝔤) : ((h.expG X : G) : 𝔸ˣ) = expUnit 𝔸 (X : 𝔸) :=
  rfl

omit [FiniteDimensional ℝ 𝔸] in
theorem coe_expG_neg_eq (X : 𝔤) : ((h.expG (-X) : G) : 𝔸ˣ) = (expUnit 𝔸 (X : 𝔸))⁻¹ := by
  rw [h.expG_neg]
  rfl

include h in
/-- **Inverse function theorem in `G`.** A map `Φ : ℝᵈ → G` that is `C¹` as a map into `𝔸` and
whose left-trivialized Jacobian at `v₀` has nonzero determinant agrees, near `v₀`, with a local
homeomorphism onto an open subset of `G`. -/
theorem exists_openPartialHomeomorph_of_det_ne_zero (b : Module.Basis (Fin d) ℝ 𝔤)
    {Φ : (Fin d → ℝ) → G} {v₀ : Fin d → ℝ}
    (hΦ : ContDiff ℝ 1 (fun w => ((Φ w : 𝔸ˣ) : 𝔸)))
    (hdet : (leftJacobian b Φ v₀).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin d → ℝ) G, v₀ ∈ e.source ∧ EqOn e Φ e.source := by
  set g : G := Φ v₀ with hg
  set log := (expPartialHomeomorph 𝔸).symm with hlogdef
  set a : 𝔸 := (((g⁻¹ : G) : 𝔸ˣ) : 𝔸) with ha
  set F : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun w => b.equivFun (subspaceProj 𝔤 (log (a * ((Φ w : 𝔸ˣ) : 𝔸)))) with hFdef
  have hF_chart : ∀ w, F w = b.equivFun (h.chart g (Φ w)) := fun w => rfl
  have hav : a * ((Φ v₀ : 𝔸ˣ) : 𝔸) = 1 := by
    rw [ha, hg, Subgroup.coe_inv, Units.inv_mul]
  have hM : HasFDerivAt (fun w => a * ((Φ w : 𝔸ˣ) : 𝔸))
      ((ContinuousLinearMap.mul ℝ 𝔸 a).comp (fderiv ℝ (fun w => ((Φ w : 𝔸ˣ) : 𝔸)) v₀)) v₀ :=
    ((hΦ.differentiable one_ne_zero v₀).hasFDerivAt).const_mul a |>.congr_fderiv (by ext; simp)
  have hlogd : HasFDerivAt log (1 : 𝔸 →L[ℝ] 𝔸) (a * ((Φ v₀ : 𝔸ˣ) : 𝔸)) := by
    rw [hav]; exact hasFDerivAt_expSymm_one
  have hFd' : HasFDerivAt F (leftJacobian b Φ v₀) v₀ := by
    have h1 := (hlogd.comp v₀ hM)
    have h2 := ((b.equivFun.toContinuousLinearEquiv : 𝔤 →L[ℝ] (Fin d → ℝ)).comp
      (subspaceProj 𝔤)).hasFDerivAt.comp v₀ h1
    refine h2.congr_fderiv ?_
    ext w
    rfl
  have hlogc : ContDiffAt ℝ 1 log (a * ((Φ v₀ : 𝔸ˣ) : 𝔸)) := by
    rw [hav]
    exact (contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt
      ((expPartialHomeomorph 𝔸).open_target.mem_nhds (one_mem_expPartialHomeomorph_target 𝔸))
  have hFc : ContDiffAt ℝ 1 F v₀ :=
    ((b.equivFun.toContinuousLinearEquiv : 𝔤 →L[ℝ] (Fin d → ℝ)).comp
      (subspaceProj 𝔤)).contDiff.contDiffAt.comp v₀
      (hlogc.comp v₀ (contDiffAt_const.mul hΦ.contDiffAt))
  set L := (leftJacobian b Φ v₀).toContinuousLinearEquivOfDetNeZero hdet
  have hFd : HasFDerivAt F (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) v₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hFd'
  set E₁ := hFc.toOpenPartialHomeomorph F hFd one_ne_zero
  have hΦcont : Continuous Φ :=
    isEmbedding_coe_coe.continuous_iff.2 hΦ.continuous
  set S := Φ ⁻¹' (h.chart g).source
  have hS : IsOpen S := (h.chart g).open_source.preimage hΦcont
  set E₂ := E₁.restrOpen S hS
  set B : OpenPartialHomeomorph (Fin d → ℝ) 𝔤 :=
    b.equivFun.toContinuousLinearEquiv.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨(E₂.trans B).trans (h.chart g).symm, ?_, ?_⟩
  · have hv₀S : v₀ ∈ S := by
      change Φ v₀ ∈ (h.chart g).source
      change (((g⁻¹ * g : G) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne
      simpa only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] using h.one_mem_nhdOne
    refine ⟨⟨⟨hFc.mem_toOpenPartialHomeomorph_source hFd one_ne_zero, hv₀S⟩, trivial⟩, ?_⟩
    change b.equivFun.symm (F v₀) ∈ (h.chart g).target
    rw [hF_chart, LinearEquiv.symm_apply_apply]
    exact (h.chart g).map_source hv₀S
  · intro w hw
    have hwS : w ∈ S := hw.1.1.2
    change (h.chart g).symm (b.equivFun.symm (F w)) = Φ w
    rw [hF_chart, LinearEquiv.symm_apply_apply]
    exact (h.chart g).left_inv hwS

/-- **Jacobian of the conjugation chart.** Let `p` be a projection of `𝔤` onto an abelian
subspace `W`, let `u = u₀ · exp Y` with `Y` the `W`-coordinate of `v`, and assume that
`1 - Ad (u⁻¹)` maps `W` into itself. Then the determinant of the left-trivialized Jacobian of
the conjugation chart at `v` equals the determinant of the endomorphism of `𝔤 / W` induced by
`1 - Ad (u⁻¹)`, times the determinant of the left-trivialized Jacobian of the translation chart
at `v`. -/
theorem det_leftJacobian_conjugationChart (b : Module.Basis (Fin d) ℝ 𝔤) {W : Submodule ℝ 𝔤}
    {p : 𝔤 →ₗ[ℝ] 𝔤} (hpW : ∀ z, p z ∈ W) (hp : ∀ z ∈ W, p z = z)
    (hW : ∀ y ∈ W, ∀ z ∈ W, Commute (y : 𝔸) (z : 𝔸)) (u₀ : G) (v : Fin d → ℝ)
    (hS : W ≤ W.comap
      (LinearMap.id - (h.adjoint (u₀ * h.expG (sliceY b p v))⁻¹).toLinearMap)) :
    (leftJacobian b (h.conjugationChart b p u₀) v).det =
      LinearMap.det (W.mapQ W _ hS) * (leftJacobian b (h.translationChart b p) v).det := by
  set XA : (Fin d → ℝ) →L[ℝ] 𝔸 := ambientCLM (sliceX b p) with hXA
  set YA : (Fin d → ℝ) →L[ℝ] 𝔸 := ambientCLM (sliceY b p) with hYA
  set E : G := h.expG (sliceX b p v) with hE
  set u : G := u₀ * h.expG (sliceY b p v) with hu
  -- the maps into `𝔸ˣ`
  have hΨ : (fun w => ((h.conjugationChart b p u₀ w : G) : 𝔸ˣ)) =
      fun w => expUnit 𝔸 (XA w) * ((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w)) * (expUnit 𝔸 (XA w))⁻¹ := by
    funext w
    simp only [conjugationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
    rfl
  have hΘ : (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) =
      fun w => expUnit 𝔸 (YA w) * (expUnit 𝔸 (XA w))⁻¹ := by
    funext w
    simp only [translationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
    rfl
  have dX := differentiableAt_expUnit_comp XA v
  have dY := differentiableAt_expUnit_comp YA v
  have dXi : DifferentiableAt ℝ (fun w => (((expUnit 𝔸 (XA w))⁻¹ : 𝔸ˣ) : 𝔸)) v := by
    simp only [coe_expUnit_inv]
    exact differentiableAt_expUnit_comp (-XA) v
  have dc : DifferentiableAt ℝ (fun _ : Fin d → ℝ => ((u₀ : 𝔸ˣ) : 𝔸)) v :=
    differentiableAt_const _
  have dcY : DifferentiableAt ℝ (fun w => (((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w) : 𝔸ˣ) : 𝔸)) v := by
    simp only [Units.val_mul]
    exact dc.mul dY
  have dXcY : DifferentiableAt ℝ
      (fun w => ((expUnit 𝔸 (XA w) * ((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w)) : 𝔸ˣ) : 𝔸)) v := by
    simp only [Units.val_mul]
    simp only [Units.val_mul] at dcY
    exact dX.mul dcY
  -- the left derivative of the `Y`-factor
  have hYc : ∀ x y, Commute (YA x) (YA y) := fun x y =>
    hW _ (hpW _) _ (hpW _)
  have ldY : leftDeriv (fun w => expUnit 𝔸 (YA w)) v = YA :=
    leftDeriv_expUnit_of_commute YA hYc v
  -- the `X`-factor: values in `𝔤`, vanishing on `W`
  set A : (Fin d → ℝ) →L[ℝ] 𝔸 := leftDeriv (fun w => expUnit 𝔸 (XA w)) v with hA
  have hAmem : ∀ x, A x ∈ 𝔤 := fun x =>
    h.inv_mul_fderiv_mem (Ψ := fun w => h.expG (sliceX b p w)) dX x
  have hAW : ∀ z ∈ W, A (b.equivFun z) = 0 := by
    intro z hz
    rw [hA, leftDeriv_expUnit_comp_apply]
    have : XA (b.equivFun z) = 0 := by
      simp [hXA, sliceX, hp z hz]
    rw [this, map_zero, mul_zero]
  let a : 𝔤 →ₗ[ℝ] 𝔤 := LinearMap.codRestrict 𝔤
    (-((A : (Fin d → ℝ) →ₗ[ℝ] 𝔸) ∘ₗ (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ))))
    (fun z => 𝔤.neg_mem (hAmem _))
  have ha_val : ∀ x, ((a (b.equivFun.symm x) : 𝔤) : 𝔸) = -A x := by
    intro x
    change -(A (b.equivFun (b.equivFun.symm x))) = -A x
    rw [b.equivFun.apply_symm_apply]
  have ha : ∀ z ∈ W, a z = 0 := by
    intro z hz
    apply Subtype.ext
    change -(A (b.equivFun z)) = 0
    rw [hAW z hz, neg_zero]
  set S : 𝔤 →ₗ[ℝ] 𝔤 := LinearMap.id - (h.adjoint u⁻¹).toLinearMap with hSdef
  set T₀ : 𝔤 →ₗ[ℝ] 𝔤 := (h.adjoint E).toLinearMap with hT₀
  -- left derivatives of the two charts
  have hldΘ : ∀ x, leftDeriv (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) v x =
      (((T₀ ∘ₗ (a + p)) (b.equivFun.symm x) : 𝔤) : 𝔸) := by
    intro x
    rw [hΘ, leftDeriv_mul dY dXi, leftDeriv_inv dX, ldY]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hT₀, LinearEquiv.coe_coe,
      adjoint_val, Submodule.coe_add, ha_val]
    show ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * YA x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸) +
        -(((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * A x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)) =
      ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * (-A x + YA x) * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)
    noncomm_ring
  have hldΨ : ∀ x, leftDeriv (fun w => ((h.conjugationChart b p u₀ w : G) : 𝔸ˣ)) v x =
      (((T₀ ∘ₗ (S ∘ₗ a + p)) (b.equivFun.symm x) : 𝔤) : 𝔸) := by
    intro x
    rw [hΨ, leftDeriv_mul dXcY dXi, leftDeriv_mul dX dcY, leftDeriv_mul dc dY, leftDeriv_inv dX,
      ldY, leftDeriv_const]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hT₀, hSdef, LinearEquiv.coe_coe,
      adjoint_val, Submodule.coe_add, ha_val, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.coe_sub]
    show ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) *
          ((((u : 𝔸ˣ))⁻¹ : 𝔸ˣ) * A x * ((u : 𝔸ˣ) : 𝔸) +
            ((((expUnit 𝔸 (YA v))⁻¹ : 𝔸ˣ) : 𝔸) * 0 * ((expUnit 𝔸 (YA v) : 𝔸ˣ) : 𝔸) + YA x)) *
          (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸) +
        -(((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * A x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)) =
      ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) *
          (-A x - (((u : 𝔸ˣ))⁻¹ : 𝔸ˣ) * -A x * ((u : 𝔸ˣ) : 𝔸) + YA x) *
        (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)
    noncomm_ring
  rw [det_leftJacobian_of_eq b _ hldΨ]
  rw [det_leftJacobian_of_eq b _ hldΘ]
  rw [LinearMap.det_comp, LinearMap.det_comp, det_sliceMap W p a S hpW hp ha hS]
  ring

omit [FiniteDimensional ℝ 𝔸] in
theorem coe_translationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) :
    (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) = fun w =>
      expUnit 𝔸 (ambientCLM (sliceY b p) w) * (expUnit 𝔸 (ambientCLM (sliceX b p) w))⁻¹ := by
  funext w
  simp only [translationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
  rfl

omit [FiniteDimensional ℝ 𝔸] in
theorem coe_conjugationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (u₀ : G) :
    (fun w => ((h.conjugationChart b p u₀ w : G) : 𝔸ˣ)) = fun w =>
      expUnit 𝔸 (ambientCLM (sliceX b p) w) * ((u₀ : 𝔸ˣ) * expUnit 𝔸 (ambientCLM (sliceY b p) w)) *
        (expUnit 𝔸 (ambientCLM (sliceX b p) w))⁻¹ := by
  funext w
  simp only [conjugationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
  rfl

omit [FiniteDimensional ℝ 𝔸] in
/-- The translation chart is smooth as a map into `𝔸`. -/
theorem contDiff_val_translationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w => (((h.translationChart b p w : G) : 𝔸ˣ) : 𝔸)) := by
  have he : (fun w => (((h.translationChart b p w : G) : 𝔸ˣ) : 𝔸)) = fun w =>
      exp (ambientCLM (sliceY b p) w) * exp ((-ambientCLM (sliceX b p)) w) := by
    funext w
    rw [show (((h.translationChart b p w : G) : 𝔸ˣ) : 𝔸) =
      ((expUnit 𝔸 (ambientCLM (sliceY b p) w) *
        (expUnit 𝔸 (ambientCLM (sliceX b p) w))⁻¹ : 𝔸ˣ) : 𝔸) from
      congrArg (fun u : 𝔸ˣ => (u : 𝔸)) (congrFun (h.coe_translationChart b p) w)]
    simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv, neg_apply]
  rw [he]
  exact ((contDiff_exp 𝔸).comp (ambientCLM (sliceY b p)).contDiff).mul
    ((contDiff_exp 𝔸).comp (-ambientCLM (sliceX b p)).contDiff)

omit [FiniteDimensional ℝ 𝔸] in
/-- The conjugation chart is smooth as a map into `𝔸`. -/
theorem contDiff_val_conjugationChart (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (u₀ : G)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w => (((h.conjugationChart b p u₀ w : G) : 𝔸ˣ) : 𝔸)) := by
  have he : (fun w => (((h.conjugationChart b p u₀ w : G) : 𝔸ˣ) : 𝔸)) = fun w =>
      exp (ambientCLM (sliceX b p) w) * (((u₀ : 𝔸ˣ) : 𝔸) * exp (ambientCLM (sliceY b p) w)) *
        exp ((-ambientCLM (sliceX b p)) w) := by
    funext w
    rw [show (((h.conjugationChart b p u₀ w : G) : 𝔸ˣ) : 𝔸) =
      ((expUnit 𝔸 (ambientCLM (sliceX b p) w) *
        ((u₀ : 𝔸ˣ) * expUnit 𝔸 (ambientCLM (sliceY b p) w)) *
        (expUnit 𝔸 (ambientCLM (sliceX b p) w))⁻¹ : 𝔸ˣ) : 𝔸) from
      congrArg (fun u : 𝔸ˣ => (u : 𝔸)) (congrFun (h.coe_conjugationChart b p u₀) w)]
    simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv, neg_apply]
  rw [he]
  exact (((contDiff_exp 𝔸).comp (ambientCLM (sliceX b p)).contDiff).mul
    (contDiff_const.mul ((contDiff_exp 𝔸).comp (ambientCLM (sliceY b p)).contDiff))).mul
    ((contDiff_exp 𝔸).comp (-ambientCLM (sliceX b p)).contDiff)

/-- For an idempotent `p`, the left-trivialized Jacobian of the translation chart at `0` is
`p - (1 - p)` in the coordinates of `b`, an involution; its determinant is nonzero. -/
theorem det_leftJacobian_translationChart_zero (b : Module.Basis (Fin d) ℝ 𝔤)
    {p : 𝔤 →ₗ[ℝ] 𝔤} (hp : ∀ z, p (p z) = p z) :
    (leftJacobian b (h.translationChart b p) 0).det ≠ 0 := by
  have dXi : DifferentiableAt ℝ
      (fun w => (((expUnit 𝔸 (ambientCLM (sliceX b p) w))⁻¹ : 𝔸ˣ) : 𝔸)) 0 := by
    simp only [coe_expUnit_inv]
    exact differentiableAt_expUnit_comp (-ambientCLM (sliceX b p)) 0
  have hT : ∀ x, leftDeriv (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) 0 x =
      (((p - (LinearMap.id - p) : 𝔤 →ₗ[ℝ] 𝔤) (b.equivFun.symm x) : 𝔤) : 𝔸) := by
    intro x
    rw [h.coe_translationChart, leftDeriv_mul (differentiableAt_expUnit_comp _ 0) dXi,
      leftDeriv_inv (differentiableAt_expUnit_comp _ 0), leftDeriv_expUnit_comp_zero,
      leftDeriv_expUnit_comp_zero]
    simp only [inv_inv, coe_expUnit, coe_expUnit_inv, map_zero, neg_zero, exp_zero, one_mul,
      mul_one, ambientCLM_apply, sliceX, sliceY, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Submodule.coe_sub, LinearEquiv.coe_coe]
    abel
  rw [det_leftJacobian_of_eq b _ hT]
  intro h0
  have hsq : (p - (LinearMap.id - p) : 𝔤 →ₗ[ℝ] 𝔤) ∘ₗ (p - (LinearMap.id - p)) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hp]
    abel
  have := congrArg LinearMap.det hsq
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

end IsExpLieAlgebra

end ConjugationChart

end Langlands.LinearLieGroup
