import Langlands.Representation.RealReductive.PositiveAdjointFormDerivation
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The complexification of a Lie algebra with a positive adjoint form

Let `𝔤` be a finite-dimensional real Lie algebra with a positive adjoint form
(`Langlands.Algebra.IsPositiveAdjointForm B θ`) and `𝔤_ℂ = ℂ ⊗[ℝ] 𝔤`. This module transfers two
facts from `PositiveAdjointFormDerivation` to `𝔤_ℂ`:

* `exists_eq_ad_of_complex_derivation`: a complex derivation of `𝔤_ℂ` vanishing on `1 ⊗ 𝔷`, where
  `𝔷` is the centre of `𝔤`, is inner, `D = ad (1 ⊗ y₁ + i ⊗ y₂)`; and
  `lie_eq_zero_of_ad_commute`: if moreover `ad Y` commutes with `ad (1 ⊗ X)`, then
  `⁅Y, 1 ⊗ X⁆ = 0`;
* `exists_complex_eigenbasis`: for `X` with `θ X = X`, `ad (1 ⊗ X)` has a basis `b` of
  eigenvectors of `𝔤_ℂ` with real eigenvalues `μ`, and `⁅b i, b j⁆` is an eigenvector for
  `μ i + μ j`.

The real and imaginary parts `reTensor`, `imTensor : 𝔤_ℂ → 𝔤` (real-linear, `a ⊗ x ↦ Re a • x`,
`a ⊗ x ↦ Im a • x`) reduce complex derivations to pairs of real derivations.
-/

noncomputable section

set_option autoImplicit false

open Module LieAlgebra
open scoped TensorProduct

namespace Langlands.Algebra.IsPositiveAdjointForm

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-! ## Real and imaginary parts -/

variable (𝔤) in
/-- The real part `a ⊗ x ↦ Re a • x` of `ℂ ⊗[ℝ] 𝔤`. -/
def reTensor : ℂ ⊗[ℝ] 𝔤 →ₗ[ℝ] 𝔤 :=
  TensorProduct.lift ((LinearMap.lsmul ℝ 𝔤).comp Complex.reLm)

variable (𝔤) in
/-- The imaginary part `a ⊗ x ↦ Im a • x` of `ℂ ⊗[ℝ] 𝔤`. -/
def imTensor : ℂ ⊗[ℝ] 𝔤 →ₗ[ℝ] 𝔤 :=
  TensorProduct.lift ((LinearMap.lsmul ℝ 𝔤).comp Complex.imLm)

@[simp] theorem reTensor_tmul (a : ℂ) (x : 𝔤) : reTensor 𝔤 (a ⊗ₜ[ℝ] x) = a.re • x := by
  simp [reTensor]

@[simp] theorem imTensor_tmul (a : ℂ) (x : 𝔤) : imTensor 𝔤 (a ⊗ₜ[ℝ] x) = a.im • x := by
  simp [imTensor]

/-- Every element of `ℂ ⊗[ℝ] 𝔤` is `1 ⊗ Re w + i ⊗ Im w`. -/
theorem one_tmul_re_add_I_tmul_im (w : ℂ ⊗[ℝ] 𝔤) :
    (1 : ℂ) ⊗ₜ[ℝ] reTensor 𝔤 w + Complex.I ⊗ₜ[ℝ] imTensor 𝔤 w = w := by
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    rw [reTensor_tmul, imTensor_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    exact Complex.re_add_im a
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    nth_rewrite 3 [← hx]
    nth_rewrite 3 [← hy]
    abel

theorem reTensor_lie_tmul (w : ℂ ⊗[ℝ] 𝔤) (y : 𝔤) :
    reTensor 𝔤 ⁅w, (1 : ℂ) ⊗ₜ[ℝ] y⁆ = ⁅reTensor 𝔤 w, y⁆ := by
  induction w using TensorProduct.inductionOn with
  | tmul a x => simp [ExtendScalars.bracket_tmul, smul_lie]
  | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]

theorem imTensor_lie_tmul (w : ℂ ⊗[ℝ] 𝔤) (y : 𝔤) :
    imTensor 𝔤 ⁅w, (1 : ℂ) ⊗ₜ[ℝ] y⁆ = ⁅imTensor 𝔤 w, y⁆ := by
  induction w using TensorProduct.inductionOn with
  | tmul a x => simp [ExtendScalars.bracket_tmul, smul_lie]
  | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]

theorem reTensor_tmul_lie (y : 𝔤) (w : ℂ ⊗[ℝ] 𝔤) :
    reTensor 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] y, w⁆ = ⁅y, reTensor 𝔤 w⁆ := by
  rw [← lie_skew, map_neg, reTensor_lie_tmul, ← lie_skew, neg_neg]

theorem imTensor_tmul_lie (y : 𝔤) (w : ℂ ⊗[ℝ] 𝔤) :
    imTensor 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] y, w⁆ = ⁅y, imTensor 𝔤 w⁆ := by
  rw [← lie_skew, map_neg, imTensor_lie_tmul, ← lie_skew, neg_neg]

/-- Two complex-linear maps out of `ℂ ⊗[ℝ] 𝔤` agreeing on the elements `1 ⊗ x` are equal. -/
theorem ext_one_tmul {N : Type*} [AddCommGroup N] [Module ℂ N] {f g : ℂ ⊗[ℝ] 𝔤 →ₗ[ℂ] N}
    (hfg : ∀ x : 𝔤, f ((1 : ℂ) ⊗ₜ[ℝ] x) = g ((1 : ℂ) ⊗ₜ[ℝ] x)) : f = g := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    have : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, hfg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The element `1 ⊗ z`, `z` central in `𝔤`, is central in `ℂ ⊗[ℝ] 𝔤`. -/
theorem lie_one_tmul_of_mem_center {z : 𝔤} (hz : z ∈ center ℝ 𝔤) (w : ℂ ⊗[ℝ] 𝔤) :
    ⁅w, (1 : ℂ) ⊗ₜ[ℝ] z⁆ = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    rw [ExtendScalars.bracket_tmul, (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 z).mp hz x,
      TensorProduct.tmul_zero]
  | add x y hx hy => rw [add_lie, hx, hy, add_zero]

variable [FiniteDimensional ℝ 𝔤] {B : LinearMap.BilinForm ℝ 𝔤} {θ : 𝔤 → 𝔤}
  (h : IsPositiveAdjointForm B θ)
include h

/-! ## Complex derivations -/

/-- **Complex derivations of `ℂ ⊗[ℝ] 𝔤` vanishing on `1 ⊗ 𝔷` are inner.** -/
theorem exists_eq_ad_of_complex_derivation (D : Module.End ℂ (ℂ ⊗[ℝ] 𝔤))
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆)
    (hc : ∀ z ∈ center ℝ 𝔤, D ((1 : ℂ) ⊗ₜ[ℝ] z) = 0) :
    ∃ y₁ y₂ : 𝔤, ∀ v, D v = ⁅(1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂, v⁆ := by
  let ι1 : 𝔤 →ₗ[ℝ] ℂ ⊗[ℝ] 𝔤 := TensorProduct.mk ℝ ℂ 𝔤 1
  let D₁ : Module.End ℝ 𝔤 := reTensor 𝔤 ∘ₗ (D.restrictScalars ℝ) ∘ₗ ι1
  let D₂ : Module.End ℝ 𝔤 := imTensor 𝔤 ∘ₗ (D.restrictScalars ℝ) ∘ₗ ι1
  have hι : ∀ x y : 𝔤, ι1 ⁅x, y⁆ = ⁅ι1 x, ι1 y⁆ := fun x y => by
    simp only [ι1, TensorProduct.mk_apply, ExtendScalars.bracket_tmul, mul_one]
  have hD₁ : ∀ x y, D₁ ⁅x, y⁆ = ⁅D₁ x, y⁆ + ⁅x, D₁ y⁆ := fun x y => by
    simp only [D₁, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [hι, hD, map_add]
    simp only [ι1, TensorProduct.mk_apply, reTensor_lie_tmul, reTensor_tmul_lie]
  have hD₂ : ∀ x y, D₂ ⁅x, y⁆ = ⁅D₂ x, y⁆ + ⁅x, D₂ y⁆ := fun x y => by
    simp only [D₂, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [hι, hD, map_add]
    simp only [ι1, TensorProduct.mk_apply, imTensor_lie_tmul, imTensor_tmul_lie]
  have hc₁ : ∀ z ∈ center ℝ 𝔤, D₁ z = 0 := fun z hz => by
    simp only [D₁, LinearMap.comp_apply, LinearMap.restrictScalars_apply, ι1,
      TensorProduct.mk_apply, hc z hz, map_zero]
  have hc₂ : ∀ z ∈ center ℝ 𝔤, D₂ z = 0 := fun z hz => by
    simp only [D₂, LinearMap.comp_apply, LinearMap.restrictScalars_apply, ι1,
      TensorProduct.mk_apply, hc z hz, map_zero]
  obtain ⟨y₁, hy₁⟩ := h.exists_eq_ad_of_derivation D₁ hD₁ hc₁
  obtain ⟨y₂, hy₂⟩ := h.exists_eq_ad_of_derivation D₂ hD₂ hc₂
  refine ⟨y₁, y₂, fun v => ?_⟩
  have hext : D = (ad ℂ (ℂ ⊗[ℝ] 𝔤) ((1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂) :
      Module.End ℂ (ℂ ⊗[ℝ] 𝔤)) := ext_one_tmul fun x => by
    rw [ad_apply, add_lie, ExtendScalars.bracket_tmul, ExtendScalars.bracket_tmul, mul_one,
      mul_one, ← hy₁, ← hy₂]
    exact (one_tmul_re_add_I_tmul_im (D ((1 : ℂ) ⊗ₜ[ℝ] x))).symm
  rw [hext, ad_apply]

omit [FiniteDimensional ℝ 𝔤] in
/-- If `ad Y` commutes with `ad (1 ⊗ X)` for `Y = 1 ⊗ y₁ + i ⊗ y₂`, then `⁅Y, 1 ⊗ X⁆ = 0`. -/
theorem lie_eq_zero_of_ad_commute (y₁ y₂ X : 𝔤)
    (hcomm : ∀ v : ℂ ⊗[ℝ] 𝔤, ⁅(1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂, ⁅(1 : ℂ) ⊗ₜ[ℝ] X, v⁆⁆ =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] X, ⁅(1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂, v⁆⁆) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = 0 := by
  set Y : ℂ ⊗[ℝ] 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] y₁ + Complex.I ⊗ₜ[ℝ] y₂
  have hc : ∀ v : ℂ ⊗[ℝ] 𝔤, ⁅⁅Y, (1 : ℂ) ⊗ₜ[ℝ] X⁆, v⁆ = 0 := fun v => by
    have := leibniz_lie Y ((1 : ℂ) ⊗ₜ[ℝ] X) v
    rw [hcomm v] at this
    rw [eq_comm] at this
    exact add_eq_right.mp this
  have hY : ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = (1 : ℂ) ⊗ₜ[ℝ] ⁅y₁, X⁆ + Complex.I ⊗ₜ[ℝ] ⁅y₂, X⁆ := by
    simp only [Y, add_lie, ExtendScalars.bracket_tmul, mul_one]
  have hre : reTensor 𝔤 ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = ⁅y₁, X⁆ := by
    rw [hY, map_add, reTensor_tmul, reTensor_tmul, Complex.one_re, Complex.I_re, one_smul,
      zero_smul, add_zero]
  have him : imTensor 𝔤 ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = ⁅y₂, X⁆ := by
    rw [hY, map_add, imTensor_tmul, imTensor_tmul, Complex.one_im, Complex.I_im, one_smul,
      zero_smul, zero_add]
  have h1 : ⁅y₁, X⁆ ∈ center ℝ 𝔤 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro u
    rw [← lie_skew, ← hre, ← reTensor_lie_tmul, hc, map_zero, neg_zero]
  have h2 : ⁅y₂, X⁆ ∈ center ℝ 𝔤 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro u
    rw [← lie_skew, ← him, ← imTensor_lie_tmul, hc, map_zero, neg_zero]
  rw [hY, h.lie_eq_zero_of_mem_center h1, h.lie_eq_zero_of_mem_center h2,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-! ## Eigenbases -/

/-- For `X` with `θ X = X`, `ad (1 ⊗ X)` has a basis of eigenvectors of `ℂ ⊗[ℝ] 𝔤` with real
eigenvalues `μ`; the bracket of two basis vectors `b i`, `b j` is an eigenvector for the eigenvalue
`μ i + μ j`. -/
theorem exists_complex_eigenbasis {X : 𝔤} (hX : θ X = X) :
    ∃ (b : Basis (Fin (finrank ℝ 𝔤)) ℂ (ℂ ⊗[ℝ] 𝔤)) (μ : Fin (finrank ℝ 𝔤) → ℝ),
      (∀ i, ⁅(1 : ℂ) ⊗ₜ[ℝ] X, b i⁆ = (μ i : ℂ) • b i) ∧
        ∀ i j, ⁅(1 : ℂ) ⊗ₜ[ℝ] X, ⁅b i, b j⁆⁆ = ((μ i + μ j : ℝ) : ℂ) • ⁅b i, b j⁆ := by
  obtain ⟨v, μ, hv⟩ := h.exists_eigenbasis hX
  have hv2 : ∀ i j, ⁅X, ⁅v i, v j⁆⁆ = (μ i + μ j) • ⁅v i, v j⁆ := fun i j => by
    rw [leibniz_lie, hv, hv, smul_lie, lie_smul, add_smul]
  refine ⟨Algebra.TensorProduct.basis ℂ v, μ, fun i => ?_, fun i j => ?_⟩
  · rw [Algebra.TensorProduct.basis_apply, ExtendScalars.bracket_tmul, mul_one, hv,
      TensorProduct.tmul_smul, Complex.coe_smul]
    rfl
  · rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply,
      ExtendScalars.bracket_tmul, mul_one, ExtendScalars.bracket_tmul, mul_one, hv2,
      TensorProduct.tmul_smul, Complex.coe_smul]
    rfl

end Langlands.Algebra.IsPositiveAdjointForm
