import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.LinearAlgebra.FixedSpaceBilinearSplitting

/-! A local chart of conjugates of elements in the centralizer slice. -/

noncomputable section

open NormedSpace Set Langlands.LinearAlgebra
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤) (g : G)

/-- The linearization of conjugation, after left translation by the inverse of `g`. -/
def adjointDifference : 𝔤 →ₗ[ℝ] 𝔤 := (h.adjoint g⁻¹).toLinearMap - LinearMap.id

local notation "D" => h.adjointDifference g
local notation "P" => LinearMap.range D × LinearMap.ker D

/-- Conjugate the translated centralizer exponential by a transverse exponential. -/
def conjugationSlice (v : P) : G :=
  h.expG (v.1 : 𝔤) * (g * h.expG (v.2 : 𝔤)) * h.expG (-(v.1 : 𝔤))

@[simp] theorem conjugationSlice_zero : h.conjugationSlice g 0 = g := by
  simp [conjugationSlice]

@[continuity] theorem continuous_conjugationSlice : Continuous (h.conjugationSlice g) := by
  have h₁ := h.continuous_expG.comp (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : P → _)))
  have h₂ := h.continuous_expG.comp (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : P → _)))
  have h₃ := h.continuous_expG.comp ((continuous_subtype_val.comp (continuous_fst :
    Continuous (Prod.fst : P → _))).neg)
  exact (h₁.mul (continuous_const.mul h₂)).mul h₃

private theorem expG_adjoint_apply (u : G) (X : 𝔤) :
    h.expG (h.adjoint u X) = u * h.expG X * u⁻¹ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  apply Subtype.ext
  apply Units.ext
  simp only [coe_expG, adjoint_val, NormedSpace.exp_units_conj, Subgroup.coe_mul, Units.val_mul,
    Subgroup.coe_inv]

theorem commute_expG_of_mem_ker_adjointDifference (Y : LinearMap.ker D) :
    Commute (h.expG (Y : 𝔤)) g := by
  have hy : h.adjoint g⁻¹ (Y : 𝔤) = Y := sub_eq_zero.mp Y.property
  have he := h.expG_adjoint_apply g⁻¹ (Y : 𝔤)
  rw [hy, inv_inv] at he
  have hg := congrArg (fun u : G => g * u) he
  change h.expG (Y : 𝔤) * g = g * h.expG (Y : 𝔤)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hg.symm

omit [FiniteDimensional ℝ 𝔸] in
private theorem hasFDerivAt_exp_linear_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] 𝔸) : HasFDerivAt (fun x => exp (L x)) L 0 := by
  have hE : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  exact (hE.comp 0 L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

omit [FiniteDimensional ℝ 𝔸] in
private theorem exp_linear_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : E →L[ℝ] 𝔸) :
    ContDiff ℝ ∞ (fun v => exp (A v) * exp (B v) * exp (C v)) ∧
      HasFDerivAt (fun v => exp (A v) * exp (B v) * exp (C v)) (A + B + C) 0 := by
  have hs (L : E →L[ℝ] 𝔸) : ContDiff ℝ ∞ (fun v => exp (L v)) :=
    (contDiff_exp 𝔸).comp L.contDiff
  refine ⟨((hs A).mul (hs B)).mul (hs C), ?_⟩
  have hd (L : E →L[ℝ] 𝔸) := hasFDerivAt_exp_linear_zero L
  refine (((hd A).fun_mul' (hd B)).fun_mul' (hd C)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [exp_zero]
  abel

/-- In the exponential chart centered at `g`, the conjugation slice has the
invertible derivative `(X, Y) ↦ D X + Y` at the origin. -/
theorem conjugationSlice_coordinates (hc : IsCompl (LinearMap.range D) (LinearMap.ker D)) :
    ContDiffAt ℝ ∞ (h.chart g ∘ h.conjugationSlice g) (0 : P) ∧
      HasFDerivAt (h.chart g ∘ h.conjugationSlice g)
        (rangeKerSliceEquiv D hc).toContinuousLinearEquiv.toContinuousLinearMap (0 : P) := by
  let X : P →L[ℝ] 𝔤 := (LinearMap.range D).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let Y : P →L[ℝ] 𝔤 := (LinearMap.ker D).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let A : P →L[ℝ] 𝔸 := 𝔤.subtypeL.comp ((h.adjoint g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp X)
  let B : P →L[ℝ] 𝔸 := 𝔤.subtypeL.comp Y
  let C : P →L[ℝ] 𝔸 := -(𝔤.subtypeL.comp X)
  let Φ (v : P) : 𝔸 := exp (A v) * exp (B v) * exp (C v)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  obtain ⟨hΦ, hdΦ⟩ : ContDiff ℝ ∞ Φ ∧ HasFDerivAt Φ (A + B + C) 0 :=
    exp_linear_product (E := P) A B C
  have hvalue (v : P) : (((g⁻¹ * h.conjugationSlice g v : G) : 𝔸ˣ) : 𝔸) = Φ v := by
    have he : g⁻¹ * h.conjugationSlice g v =
        h.expG (h.adjoint g⁻¹ (v.1 : 𝔤)) * h.expG (v.2 : 𝔤) * h.expG (-(v.1 : 𝔤)) := by
      rw [h.expG_adjoint_apply, inv_inv, conjugationSlice]
      simp only [mul_assoc]
    rw [he]
    rfl
  let log := (expPartialHomeomorph 𝔸).symm
  have hcoord : (h.chart g : G → 𝔤) ∘ h.conjugationSlice g = subspaceProj 𝔤 ∘ log ∘ Φ := by
    funext v
    change subspaceProj 𝔤 (log (((g⁻¹ * h.conjugationSlice g v : G) : 𝔸ˣ) : 𝔸)) =
      subspaceProj 𝔤 (log (Φ v))
    rw [hvalue]
  have hlog : ContDiffAt ℝ ∞ log (Φ 0) :=
    (contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt ((expPartialHomeomorph 𝔸).open_target.mem_nhds
      (hΦ0.symm ▸ one_mem_expPartialHomeomorph_target 𝔸))
  have hdlog : HasFDerivAt log (1 : 𝔸 →L[ℝ] 𝔸) (Φ 0) := hΦ0.symm ▸ hasFDerivAt_expSymm_one
  rw [hcoord]
  refine ⟨(subspaceProj 𝔤).contDiff.contDiffAt.comp 0 (hlog.comp 0 hΦ.contDiffAt), ?_⟩
  have hdL : HasFDerivAt (log ∘ Φ) (A + B + C) (0 : P) :=
    (hdlog.comp (0 : P) hdΦ).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  refine ((subspaceProj 𝔤).hasFDerivAt.comp (0 : P) hdL).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change subspaceProj 𝔤 (A v + B v + C v) = rangeKerSliceEquiv D hc v
  rw [rangeKerSliceEquiv_apply]
  have he : A v + B v + C v = ((D (v.1 : 𝔤) + (v.2 : 𝔤) : 𝔤) : 𝔸) := by
    change ((h.adjoint g⁻¹ (v.1 : 𝔤) : 𝔤) : 𝔸) + ((v.2 : 𝔤) : 𝔸) + -((v.1 : 𝔤) : 𝔸) =
      (((h.adjoint g⁻¹ (v.1 : 𝔤) - (v.1 : 𝔤)) + (v.2 : 𝔤) : 𝔤) : 𝔸)
    simp only [Submodule.coe_add, Submodule.coe_sub]
    abel
  rw [he, subspaceProj_coe]

/-- A local homeomorphism at a point with complementary fixed and transverse adjoint spaces. -/
def SemisimpleConjugationCoordinatesStatement : Prop :=
  IsCompl (LinearMap.range D) (LinearMap.ker D) →
    ∃ e : OpenPartialHomeomorph P G, (0 : P) ∈ e.source ∧
      EqOn e (h.conjugationSlice g) e.source

theorem semisimpleConjugationCoordinates : h.SemisimpleConjugationCoordinatesStatement g := by
  intro hc
  obtain ⟨hs, hd⟩ := h.conjugationSlice_coordinates g hc
  let F := hs.toOpenPartialHomeomorph _ hd (by simp)
  let S := (h.conjugationSlice g) ⁻¹' (h.chart g).source
  have hS : IsOpen S := (h.chart g).open_source.preimage (h.continuous_conjugationSlice g)
  have hgs : g ∈ (h.chart g).source := by
    change (((g⁻¹ * g : G) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne
    simpa only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] using h.one_mem_nhdOne
  have h0S : (0 : P) ∈ S := by simpa [S] using hgs
  let F' := F.restrOpen S hS
  let e := F'.trans (h.chart g).symm
  have h0F : (0 : P) ∈ F.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e, ⟨⟨h0F, h0S⟩, ?_⟩, fun v hv => ?_⟩
  · change h.chart g (h.conjugationSlice g 0) ∈ (h.chart g).target
    exact (h.chart g).map_source h0S
  · change (h.chart g).symm (h.chart g (h.conjugationSlice g v)) = h.conjugationSlice g v
    exact (h.chart g).left_inv hv.1.2

end Langlands.LinearLieGroup.IsExpLieAlgebra
