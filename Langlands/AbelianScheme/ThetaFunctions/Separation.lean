import Langlands.AbelianScheme.ThetaFunctions.Existence
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Theta functions of `3 H` separate the points of the torus

Let `H` be a `ThetaForm` for a full lattice `Λ` in `ℂ^d`. If two points `z₁`, `z₂` have
proportional values under all theta functions of `3 H`, then `z₂ - z₁ ∈ Λ`.

The proof follows Mumford, *Abelian varieties*, §3 (proof of the Lefschetz theorem), with a
Heisenberg-group argument replacing the dimension count.

* Applying the hypothesis to the triple products `f (z - a) f (z - b) f (z + a + b)` of a theta
  function `f` of `H` gives, for `σ = z₂ - z₁`, the identity
  `f (x + σ) f (y + σ) f (s - x - y + σ) = γ f x f y f (s - x - y)`. Differentiating along
  `(x + t u, y - t u)` and a Wronskian argument show `f (x + σ) = A exp (ℓ x) f x` with `ℓ`
  complex linear (`exists_eq_mul_exp_of_mul_mul_eq`); comparing with the functional equation
  and using that `Λ` spans `ℂ^d` over `ℝ` gives `ℓ = π H(·, σ)`.
* If `σ ∉ Λ`, a vector `τ` with `Im H(τ, Λ) ⊆ ℤ` and `Im H(τ, σ) ∉ ℤ` exists (dual basis for
  the nondegenerate form `Im H`). The translate `exp (-π H(z, τ)) f (z + τ)` is again a theta
  function of `H`, but its multiplier under `z ↦ z + σ` differs from that of `f` by
  `exp (2 π i Im H(τ, σ)) ≠ 1`; then `f` plus its translate has no such multiplier. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex Langlands.Analysis.SeveralComplex
open scoped Real

section TripleProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Directional derivatives of a holomorphic function on a finite-dimensional space are
continuous. -/
theorem continuous_fderiv_apply_of_differentiable {f : E → ℂ} (hf : Differentiable ℂ f)
    (u : E) : Continuous fun x => fderiv ℂ f x u :=
  ((contDiff_of_differentiable hf 1).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

/-- If `f` and `ψ` are nonzero holomorphic functions on `E` with
`ψ x ψ y ψ (s - x - y) = γ f x f y f (s - x - y)` for all `x, y`, then `ψ = A exp (ℓ) f` for a
constant `A` and a continuous complex linear form `ℓ`. -/
theorem exists_eq_mul_exp_of_mul_mul_eq {f ψ : E → ℂ} (hf : Differentiable ℂ f)
    (hψ : Differentiable ℂ ψ) (hf0 : f ≠ 0) (hψ0 : ψ ≠ 0) {s : E} {γ : ℂ}
    (h : ∀ x y, ψ x * ψ y * ψ (s - x - y) = γ * (f x * f y * f (s - x - y))) :
    ∃ (A : ℂ) (ℓ : E →L[ℂ] ℂ), ∀ x, ψ x = A * cexp (ℓ x) * f x := by
  have hprod : ∀ {g : E → ℂ}, Differentiable ℂ g → ∀ c x : E,
      HasFDerivAt (fun x' => g x' * g (c - x'))
        (g x • ((fderiv ℂ g (c - x)).comp (-ContinuousLinearMap.id ℂ E)) +
          g (c - x) • fderiv ℂ g x) x := by
    intro g hg c x
    exact (hg x).hasFDerivAt.mul
      ((hg (c - x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub c))
  -- Differentiating the identity along `(x + t u, y - t u)`.
  have h1 : ∀ u x y, ψ (s - x - y) *
      (f y * ψ y * (f x * fderiv ℂ ψ x u - ψ x * fderiv ℂ f x u) -
        f x * ψ x * (f y * fderiv ℂ ψ y u - ψ y * fderiv ℂ f y u)) = 0 := by
    intro u x y
    have hfun : (fun x' => ψ (s - x - y) * (ψ x' * ψ (x + y - x'))) =
        fun x' => γ * f (s - x - y) * (f x' * f (x + y - x')) := by
      funext x'
      have hx' := h x' (x + y - x')
      rw [show s - x' - (x + y - x') = s - x - y by abel] at hx'
      linear_combination hx'
    have hD := ((hprod hψ (x + y) x).const_mul (ψ (s - x - y))).unique
      (by rw [hfun]; exact (hprod hf (x + y) x).const_mul (γ * f (s - x - y)))
    have hDu := congrArg (fun L : E →L[ℂ] ℂ => L u) hD
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, add_sub_cancel_left] at hDu
    have h0 := h x y
    linear_combination (f x * f y) * hDu -
      (f y * fderiv ℂ f x u - f x * fderiv ℂ f y u) * h0
  -- By density, the factor `ψ (s - x - y)` can be removed.
  have h2 : ∀ u x y, f y * ψ y * (f x * fderiv ℂ ψ x u - ψ x * fderiv ℂ f x u) =
      f x * ψ x * (f y * fderiv ℂ ψ y u - ψ y * fderiv ℂ f y u) := by
    intro u x y
    have hp : Differentiable ℂ fun x' => ψ (s - x' - y) :=
      hψ.comp (((differentiable_const s).sub differentiable_id).sub_const y)
    have hp0 : (fun x' => ψ (s - x' - y)) ≠ 0 := by
      intro hzero
      apply hψ0
      funext z
      have hz := congrFun hzero (s - z - y)
      simp only [Pi.zero_apply, show s - (s - z - y) - y = z by abel] at hz
      exact hz
    have hcf := continuous_fderiv_apply_of_differentiable hf u
    have hcψ := continuous_fderiv_apply_of_differentiable hψ u
    have hfc := hf.continuous
    have hψc := hψ.continuous
    have hg : Continuous fun x' =>
        f y * ψ y * (f x' * fderiv ℂ ψ x' u - ψ x' * fderiv ℂ f x' u) -
          f x' * ψ x' * (f y * fderiv ℂ ψ y u - ψ y * fderiv ℂ f y u) := by
      fun_prop
    have h3 := eq_zero_of_mul_eq_zero hp hp0 hg (fun x' => h1 u x' y)
    exact sub_eq_zero.1 (congrFun h3 x)
  -- The Wronskians are proportional to `f ψ`.
  obtain ⟨y₀, hfy₀, hψy₀⟩ : ∃ y₀, f y₀ ≠ 0 ∧ ψ y₀ ≠ 0 := by
    obtain ⟨y₀, hy₁, hy₂⟩ := ((dense_ne_zero hf hf0).inter_of_isOpen_left
      (dense_ne_zero hψ hψ0) (isOpen_ne_fun hf.continuous continuous_const)).nonempty
    exact ⟨y₀, hy₁, hy₂⟩
  have hP : f y₀ * ψ y₀ ≠ 0 := mul_ne_zero hfy₀ hψy₀
  have hinv : (f y₀ * ψ y₀)⁻¹ * (f y₀ * ψ y₀) = 1 := inv_mul_cancel₀ hP
  let ℓ : E →L[ℂ] ℂ := (f y₀ * ψ y₀)⁻¹ • (f y₀ • fderiv ℂ ψ y₀ - ψ y₀ • fderiv ℂ f y₀)
  have hℓ : ∀ u, ℓ u = (f y₀ * ψ y₀)⁻¹ * (f y₀ * fderiv ℂ ψ y₀ u - ψ y₀ * fderiv ℂ f y₀ u) :=
    fun u => rfl
  have hW : ∀ u x, f x * fderiv ℂ ψ x u - ψ x * fderiv ℂ f x u = ℓ u * (f x * ψ x) := by
    intro u x
    have hx := h2 u x y₀
    rw [hℓ]
    linear_combination (f y₀ * ψ y₀)⁻¹ * hx -
      (f x * fderiv ℂ ψ x u - ψ x * fderiv ℂ f x u) * hinv
  -- Wronskian criterion for `f` and `ψ exp (-ℓ)`.
  have hgd : ∀ x, HasFDerivAt (fun x => ψ x * cexp (-ℓ x))
      (ψ x • (cexp (-ℓ x) • -ℓ) + cexp (-ℓ x) • fderiv ℂ ψ x) x := fun x =>
    (hψ x).hasFDerivAt.mul (ℓ.hasFDerivAt.neg.cexp)
  have hgdiff : Differentiable ℂ fun x => ψ x * cexp (-ℓ x) := fun x => (hgd x).differentiableAt
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf0
  have hwr := mul_eq_mul_of_wronskian_eq_zero hf hgdiff hx₀ (fun x v => by
    rw [(hgd x).fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    linear_combination (cexp (-ℓ x)) * hW v x)
  refine ⟨ψ x₀ * cexp (-ℓ x₀) / f x₀, ℓ, fun x => ?_⟩
  have hx := hwr x
  have he : cexp (-ℓ x) * cexp (ℓ x) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hinv₀ : (f x₀)⁻¹ * f x₀ = 1 := inv_mul_cancel₀ hx₀
  rw [div_eq_mul_inv]
  linear_combination (f x₀)⁻¹ * cexp (ℓ x) * hx - ψ x * hinv₀ - ψ x * (f x₀)⁻¹ * f x₀ * he

end TripleProduct

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (H : ThetaForm Λ)

/-! ### The imaginary part of `H` -/

/-- The imaginary part `Im H` of `H`, a real bilinear form. -/
def imForm : LinearMap.BilinForm ℝ (Fin d → ℂ) :=
  LinearMap.mk₂ ℝ (fun x y => (H x y).im)
    (fun x y z => by simp only [H.map_add_left, add_im])
    (fun c x y => by rw [← Complex.coe_smul, H.map_smul_left, im_ofReal_mul, smul_eq_mul])
    (fun x y z => by simp only [H.map_add_right, add_im])
    (fun c x y => by
      rw [← Complex.coe_smul, H.map_smul_right, conj_ofReal, im_ofReal_mul, smul_eq_mul])

theorem imForm_apply (x y : Fin d → ℂ) : H.imForm x y = (H x y).im := rfl

/-- `Im H` is nondegenerate: `Im H(m, i m) = -Re H(m, m)`. -/
theorem imForm_nondegenerate : H.imForm.Nondegenerate := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · by_contra hm0
    have hpos := H.re_pos hm0
    have h := hm (I • m)
    rw [imForm_apply, H.map_smul_right, conj_I] at h
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      neg_eq_zero] at h
    linarith
  · by_contra hm0
    have hpos := H.re_pos hm0
    have h := hm (I • m)
    rw [imForm_apply, H.map_smul_left] at h
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add] at h
    linarith

/-- If `σ ∉ Λ`, some `τ` has `Im H(τ, u) ∈ ℤ` for all `u ∈ Λ` but `Im H(τ, σ) ∉ ℤ`. -/
theorem exists_im_int_of_notMem [DiscreteTopology Λ] [IsZLattice ℝ Λ] {σ : Fin d → ℂ}
    (hσ : σ ∉ Λ) :
    ∃ τ : Fin d → ℂ, (∀ u ∈ Λ, ∃ n : ℤ, (H τ u).im = n) ∧ ∀ n : ℤ, (H τ σ).im ≠ n := by
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let b := b₀.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range b) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
  have hmem : ∀ x, x ∈ Λ ↔ ∀ i, b.repr x i ∈ Set.range (algebraMap ℤ ℝ) := fun x => by
    rw [← b.mem_span_iff_repr_mem ℤ x, hspan]
  have hτ : ∀ i, ∃ τ : Fin d → ℂ, ∀ x, (H τ x).im = b.repr x i := fun i =>
    ⟨(H.imForm.toDual H.imForm_nondegenerate).symm (b.coord i), fun x => by
      rw [← imForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.coord_apply]⟩
  obtain ⟨i, hi⟩ : ∃ i, b.repr σ i ∉ Set.range (algebraMap ℤ ℝ) := by
    by_contra hall
    push Not at hall
    exact hσ ((hmem σ).2 hall)
  obtain ⟨τ, hτ⟩ := hτ i
  refine ⟨τ, fun u hu => ?_, fun n hn => hi ⟨n, ?_⟩⟩
  · obtain ⟨n, hn⟩ := (hmem u).1 hu i
    exact ⟨n, by rw [hτ, ← hn, algebraMap_int_eq, eq_intCast]⟩
  · rw [algebraMap_int_eq, eq_intCast, ← hτ, hn]

/-! ### Translates of theta functions -/

/-- The translate `z ↦ exp (-π H(z, τ)) f (z + τ)` of `f` by `τ`. -/
def translate (τ : Fin d → ℂ) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  cexp (-(π * H z τ)) * f (z + τ)

/-- If `Im H(τ, Λ) ⊆ ℤ`, translation by `τ` preserves the theta functions of `H`. -/
theorem translate_mem {τ : Fin d → ℂ} (hτ : ∀ u ∈ Λ, ∃ n : ℤ, (H τ u).im = n)
    {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace) : H.translate τ f ∈ H.thetaSpace := by
  refine ⟨?_, fun u hu z => ?_⟩
  · show Differentiable ℂ fun z => cexp (-(π * H.left τ z)) * f (z + τ)
    exact (((H.left τ).differentiable.const_mul (π : ℂ)).neg.cexp).mul
      (hf.1.comp (differentiable_id.add_const τ))
  · obtain ⟨n, hn⟩ := hτ u hu
    simp only [translate]
    rw [show z + u + τ = z + τ + u by abel, hf.2 u hu (z + τ), H.factor_add, H.map_add_left]
    have hζ : cexp (π * H τ u) * cexp (-(π * H u τ)) = 1 := by
      rw [← Complex.exp_add, Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      have hs := H.sub_swap τ u
      rw [hn] at hs
      push_cast at hs
      linear_combination (π : ℂ) * hs
    have he : cexp (-(π * (H z τ + H u τ))) = cexp (-(π * H z τ)) * cexp (-(π * H u τ)) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [he]
    linear_combination (H.factor u z * cexp (-(π * H z τ)) * f (z + τ)) * hζ

theorem translate_ne_zero (τ : Fin d → ℂ) {f : (Fin d → ℂ) → ℂ} (hf0 : f ≠ 0) :
    H.translate τ f ≠ 0 := by
  intro h
  apply hf0
  funext z
  have hz := congrFun h (z - τ)
  simp only [translate, Pi.zero_apply, sub_add_cancel, mul_eq_zero, Complex.exp_ne_zero,
    false_or] at hz
  exact hz

/-- The multiplier of the translate under `z ↦ z + σ` acquires the factor
`exp (π (H(τ, σ) - H(σ, τ)))`. -/
theorem translate_add {τ σ : Fin d → ℂ} {f : (Fin d → ℂ) → ℂ} {A : ℂ}
    (hA : ∀ x, f (x + σ) = A * cexp (π * H x σ) * f x) (z : Fin d → ℂ) :
    H.translate τ f (z + σ) =
      A * cexp (π * (H τ σ - H σ τ)) * cexp (π * H z σ) * H.translate τ f z := by
  simp only [translate]
  rw [show z + σ + τ = z + τ + σ by abel, hA, H.map_add_left, H.map_add_left]
  have e1 : cexp (-(π * (H z τ + H σ τ))) * cexp (π * (H z σ + H τ σ)) =
      cexp (π * (H τ σ - H σ τ)) * cexp (π * H z σ) * cexp (-(π * H z τ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (A * f (z + τ)) * e1

/-! ### The multiplier of a translation -/

/-- If a nonzero theta function satisfies `f (x + σ) = A exp (ℓ x) f x` with `ℓ` complex
linear, then `ℓ = π H(·, σ)`. -/
theorem eq_of_add_eq_mul_exp [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace)
    (hf0 : f ≠ 0) {σ : Fin d → ℂ} {A : ℂ} {ℓ : (Fin d → ℂ) →L[ℂ] ℂ}
    (hA : ∀ x, f (x + σ) = A * cexp (ℓ x) * f x) (x : Fin d → ℂ) :
    ℓ x = π * H x σ := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf0
  have hA0 : A ≠ 0 := by
    rintro rfl
    apply hf0
    funext x
    have hx := hA (x - σ)
    simp only [sub_add_cancel, zero_mul] at hx
    exact hx
  have hΛ : ∀ u ∈ Λ, ∃ n : ℤ, ℓ u = π * H σ u + n * (2 * π * I) := by
    intro u hu
    rw [← Complex.exp_eq_exp_iff_exists_int]
    have h1 := hA (x₀ + u)
    rw [show x₀ + u + σ = x₀ + σ + u by abel, hf.2 u hu (x₀ + σ), hA x₀, hf.2 u hu x₀,
      H.factor_add, map_add, Complex.exp_add] at h1
    have hne : A * cexp (ℓ x₀) * H.factor u x₀ * f x₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 (Complex.exp_ne_zero _))
        (H.factor_ne_zero u x₀)) hx₀
    apply mul_left_cancel₀ hne
    linear_combination -h1
  have hre : ∀ u, (ℓ u).re = π * (H σ u).re := by
    let r : (Fin d → ℂ) →ₗ[ℝ] ℝ :=
      Complex.reLm ∘ₗ (ℓ.toLinearMap.restrictScalars ℝ - (π : ℝ) • H.rightReal σ)
    have hr : r = 0 := LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ))
      (fun u hu => by
        obtain ⟨n, hn⟩ := hΛ u hu
        simp only [r, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
          Complex.reLm_coe, sub_re, smul_re, smul_eq_mul, rightReal]
        rw [hn]
        simp)
    intro u
    have hu := LinearMap.congr_fun hr u
    simp only [r, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
      Complex.reLm_coe, sub_re, smul_re, smul_eq_mul, rightReal] at hu
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at hu
    linarith
  apply Complex.ext
  · rw [hre x, re_ofReal_mul, H.re_symm]
  · have h1 := hre (I • x)
    rw [map_smul, smul_eq_mul, H.map_smul_right, conj_I] at h1
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_mul, neg_re,
      neg_neg] at h1
    rw [im_ofReal_mul]
    rw [H.im_antisymm x σ] at h1
    linarith

/-- **Step A.** If the translate of a theta function `f` of `H` by `σ` satisfies the triple
identity `f (x + σ) f (y + σ) f (s - x - y + σ) = γ f x f y f (s - x - y)`, then
`f (x + σ) = A exp (π H(x, σ)) f x` for a constant `A`. -/
theorem exists_add_eq_mul_exp [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace)
    {σ s : Fin d → ℂ} {γ : ℂ}
    (h : ∀ x y, f (x + σ) * f (y + σ) * f (s - x - y + σ) = γ * (f x * f y * f (s - x - y))) :
    ∃ A : ℂ, ∀ x, f (x + σ) = A * cexp (π * H x σ) * f x := by
  by_cases hf0 : f = 0
  · exact ⟨0, fun x => by simp [hf0]⟩
  have hψ : Differentiable ℂ fun x => f (x + σ) := hf.1.comp (differentiable_id.add_const σ)
  have hψ0 : (fun x => f (x + σ)) ≠ 0 := by
    intro h0
    apply hf0
    funext z
    have hz := congrFun h0 (z - σ)
    simp only [Pi.zero_apply, sub_add_cancel] at hz
    exact hz
  obtain ⟨A, ℓ, hA⟩ := exists_eq_mul_exp_of_mul_mul_eq hf.1 hψ hf0 hψ0 h
  exact ⟨A, fun x => by rw [hA x, H.eq_of_add_eq_mul_exp hf hf0 hA x]⟩

/-- **Step C.** If every theta function of `H` has a multiplier `A exp (π H(x, σ))` under
`x ↦ x + σ` and `H` has a nonzero theta function, then `σ ∈ Λ`. -/
theorem mem_of_forall_add_eq [DiscreteTopology Λ] [IsZLattice ℝ Λ] {σ : Fin d → ℂ}
    {θ : (Fin d → ℂ) → ℂ} (hθ : θ ∈ H.thetaSpace) (hθ0 : θ ≠ 0)
    (h : ∀ f ∈ H.thetaSpace, ∃ A : ℂ, ∀ x, f (x + σ) = A * cexp (π * H x σ) * f x) :
    σ ∈ Λ := by
  by_contra hσ
  obtain ⟨τ, hτΛ, hτσ⟩ := H.exists_im_int_of_notMem hσ
  have hθ'mem := H.translate_mem hτΛ hθ
  have hθ'0 := H.translate_ne_zero τ hθ0
  obtain ⟨A, hA⟩ := h θ hθ
  obtain ⟨A'', hA''⟩ := h (θ + H.translate τ θ) (add_mem hθ hθ'mem)
  have hθ'σ := H.translate_add (τ := τ) hA
  set θ' := H.translate τ θ
  set ζ := cexp (π * (H τ σ - H σ τ)) with hζdef
  have hζ : ζ ≠ 1 := by
    intro h1
    rw [hζdef, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    apply hτσ n
    rw [H.sub_swap τ σ] at hn
    have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hc : ((H τ σ).im : ℂ) = n := by
      apply mul_right_cancel₀ h2πI
      linear_combination hn
    exact_mod_cast hc
  have hA0 : A ≠ 0 := by
    rintro rfl
    apply hθ0
    funext x
    have hx := hA (x - σ)
    simp only [sub_add_cancel, zero_mul] at hx
    exact hx
  have hE1 : ∀ z, (A - A'') * θ z + (A * ζ - A'') * θ' z = 0 := by
    intro z
    have h1 := hA'' z
    simp only [Pi.add_apply, hA z, hθ'σ z] at h1
    apply mul_left_cancel₀ (Complex.exp_ne_zero (π * H z σ))
    linear_combination h1
  have hE2 : ∀ z, (A * ζ - A'') * A * (ζ - 1) * θ' z = 0 := by
    intro z
    have h1 := hE1 (z + σ)
    rw [hA z, hθ'σ z] at h1
    have h0 := hE1 z
    apply mul_left_cancel₀ (Complex.exp_ne_zero (π * H z σ))
    linear_combination h1 - A * cexp (π * H z σ) * h0
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hθ'0
  have hA'' : A * ζ - A'' = 0 := by
    have hne : A * (ζ - 1) * θ' z₀ ≠ 0 := mul_ne_zero (mul_ne_zero hA0 (sub_ne_zero.2 hζ)) hz₀
    have h3 : (A * ζ - A'') * (A * (ζ - 1) * θ' z₀) = 0 := by linear_combination hE2 z₀
    exact (mul_eq_zero.1 h3).resolve_right hne
  apply hθ0
  funext z
  have h4 := hE1 z
  rw [hA'', zero_mul, add_zero] at h4
  have hne : A - A'' ≠ 0 := by
    rw [show A - A'' = A * (1 - ζ) by linear_combination hA'']
    exact mul_ne_zero hA0 (sub_ne_zero.2 (Ne.symm hζ))
  exact (mul_eq_zero.1 h4).resolve_left hne

/-- **Separation of points.** If all theta functions `φ` of `3 H` satisfy `φ z₂ = γ φ z₁`, then
`z₂ - z₁ ∈ Λ`. -/
theorem sub_mem_of_forall_eq_mul [DiscreteTopology Λ] [IsZLattice ℝ Λ] {z₁ z₂ : Fin d → ℂ}
    {γ : ℂ} (h : ∀ φ ∈ (H.scale 3 three_ne_zero).thetaSpace, φ z₂ = γ * φ z₁) :
    z₂ - z₁ ∈ Λ := by
  obtain ⟨θ, hθ, hθ0⟩ := H.exists_mem_ne_zero
  refine H.mem_of_forall_add_eq hθ hθ0 (fun f hf =>
    H.exists_add_eq_mul_exp hf (s := z₁ + z₁ + z₁) (γ := γ) (fun x y => ?_))
  have hxy := h _ (H.tripleProduct_mem hf (z₁ - x) (z₁ - y))
  rw [show z₂ - (z₁ - x) = x + (z₂ - z₁) by abel, show z₂ - (z₁ - y) = y + (z₂ - z₁) by abel,
    show z₂ + (z₁ - x) + (z₁ - y) = z₁ + z₁ + z₁ - x - y + (z₂ - z₁) by abel,
    show z₁ - (z₁ - x) = x by abel, show z₁ - (z₁ - y) = y by abel,
    show z₁ + (z₁ - x) + (z₁ - y) = z₁ + z₁ + z₁ - x - y by abel] at hxy
  exact hxy

end ThetaForm

end Langlands.AbelianScheme
