import Langlands.AbelianScheme.ThetaFunctions.Separation

/-! # Theta functions of `3 H` separate tangent vectors

Let `H` be a `ThetaForm` for a full lattice `Λ` in `ℂ^d`. If the derivatives of all theta
functions `φ` of `3 H` at a point `z₀` in the direction `v` satisfy `Dφ(z₀) v = c φ(z₀)`, then
`v = 0`.

The argument parallels the separation of points (Mumford, *Abelian varieties*, §3). For a
nonzero theta function `θ` of `H`, differentiating the triple products
`θ (z - a) θ (z - b) θ (z + a + b)` gives, with `θ' = Dθ(·) v` and `w = s - x - y`,
`θ' x θ y θ w + θ x θ' y θ w + θ x θ y θ' w = c θ x θ y θ w`.
Differentiating along `(x + t u, y - t u)` and a Wronskian argument show
`θ' x = (ℓ x + κ) θ x` with `ℓ` complex linear (`exists_eq_linear_add_mul_of_sum_eq`).
Differentiating the functional equation of `θ` gives `ℓ u = π H(v, u)` for `u ∈ Λ`, hence for all
`u`, since `Λ` spans `ℂ^d` over `ℝ`. As `ℓ` is complex linear and `H(v, ·)` is conjugate linear,
`H(v, v) = 0`, so `v = 0`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex Langlands.Analysis.SeveralComplex
open scoped Real

section TripleProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- If `f ≠ 0` and `g` are holomorphic functions on `E` with
`g x f y f w + f x g y f w + f x f y g w = c f x f y f w` for all `x, y` and `w = s - x - y`, then
`g = (ℓ + κ) f` for a constant `κ` and a continuous complex linear form `ℓ`. -/
theorem exists_eq_linear_add_mul_of_sum_eq {f g : E → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : f ≠ 0) {s : E} {c : ℂ}
    (h : ∀ x y, g x * f y * f (s - x - y) + f x * g y * f (s - x - y) +
      f x * f y * g (s - x - y) = c * (f x * f y * f (s - x - y))) :
    ∃ (κ : ℂ) (ℓ : E →L[ℂ] ℂ), ∀ x, g x = (ℓ x + κ) * f x := by
  have hprod : ∀ {p q : E → ℂ}, Differentiable ℂ p → Differentiable ℂ q → ∀ c x : E,
      HasFDerivAt (fun x' => p x' * q (c - x'))
        (p x • ((fderiv ℂ q (c - x)).comp (-ContinuousLinearMap.id ℂ E)) +
          q (c - x) • fderiv ℂ p x) x := by
    intro p q hp hq c x
    exact (hp x).hasFDerivAt.mul
      ((hq (c - x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub c))
  -- Differentiating the identity along `(x + t u, y - t u)`.
  have h1 : ∀ u x y, f (s - x - y) *
      (f y ^ 2 * (f x * fderiv ℂ g x u - g x * fderiv ℂ f x u) -
        f x ^ 2 * (f y * fderiv ℂ g y u - g y * fderiv ℂ f y u)) = 0 := by
    intro u x y
    have hfun : (fun x' => f (s - x - y) * (g x' * f (x + y - x') + f x' * g (x + y - x'))) =
        fun x' => (c * f (s - x - y) - g (s - x - y)) * (f x' * f (x + y - x')) := by
      funext x'
      have hx' := h x' (x + y - x')
      rw [show s - x' - (x + y - x') = s - x - y by abel] at hx'
      linear_combination hx'
    have hS : HasFDerivAt
        (fun x' => f (s - x - y) * (g x' * f (x + y - x') + f x' * g (x + y - x'))) _ x :=
      ((hprod hg hf (x + y) x).add (hprod hf hg (x + y) x)).const_mul (f (s - x - y))
    have hB : HasFDerivAt
        (fun x' => (c * f (s - x - y) - g (s - x - y)) * (f x' * f (x + y - x'))) _ x :=
      (hprod hf hf (x + y) x).const_mul (c * f (s - x - y) - g (s - x - y))
    have hD := hS.unique (by rw [hfun]; exact hB)
    have hDu := congrArg (fun L : E →L[ℂ] ℂ => L u) hD
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, add_sub_cancel_left] at hDu
    have h0 := h x y
    linear_combination (f x * f y) * hDu -
      (f x * -fderiv ℂ f y u + f y * fderiv ℂ f x u) * h0
  -- By density, the factor `f (s - x - y)` can be removed.
  have h2 : ∀ u x y, f y ^ 2 * (f x * fderiv ℂ g x u - g x * fderiv ℂ f x u) =
      f x ^ 2 * (f y * fderiv ℂ g y u - g y * fderiv ℂ f y u) := by
    intro u x y
    have hp : Differentiable ℂ fun x' => f (s - x' - y) :=
      hf.comp (((differentiable_const s).sub differentiable_id).sub_const y)
    have hp0 : (fun x' => f (s - x' - y)) ≠ 0 := by
      intro hzero
      apply hf0
      funext z
      have hz := congrFun hzero (s - z - y)
      simp only [Pi.zero_apply, show s - (s - z - y) - y = z by abel] at hz
      exact hz
    have hcf := continuous_fderiv_apply_of_differentiable hf u
    have hcg := continuous_fderiv_apply_of_differentiable hg u
    have hfc := hf.continuous
    have hgc := hg.continuous
    have hc : Continuous fun x' =>
        f y ^ 2 * (f x' * fderiv ℂ g x' u - g x' * fderiv ℂ f x' u) -
          f x' ^ 2 * (f y * fderiv ℂ g y u - g y * fderiv ℂ f y u) := by
      fun_prop
    have h3 := eq_zero_of_mul_eq_zero hp hp0 hc (fun x' => h1 u x' y)
    exact sub_eq_zero.1 (congrFun h3 x)
  -- The Wronskians are proportional to `f ^ 2`.
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hf0
  have hP : f y₀ ^ 2 ≠ 0 := pow_ne_zero 2 hy₀
  have hinv : (f y₀ ^ 2)⁻¹ * f y₀ ^ 2 = 1 := inv_mul_cancel₀ hP
  let ℓ : E →L[ℂ] ℂ := (f y₀ ^ 2)⁻¹ • (f y₀ • fderiv ℂ g y₀ - g y₀ • fderiv ℂ f y₀)
  have hℓ : ∀ u, ℓ u = (f y₀ ^ 2)⁻¹ * (f y₀ * fderiv ℂ g y₀ u - g y₀ * fderiv ℂ f y₀ u) :=
    fun u => rfl
  have hM : ∀ u x, f x * fderiv ℂ g x u - g x * fderiv ℂ f x u = ℓ u * f x ^ 2 := by
    intro u x
    have hx := h2 u x y₀
    rw [hℓ]
    linear_combination (f y₀ ^ 2)⁻¹ * hx -
      (f x * fderiv ℂ g x u - g x * fderiv ℂ f x u) * hinv
  -- Wronskian criterion for `f` and `g - ℓ f`.
  have hGd : ∀ x, HasFDerivAt (fun x => g x - ℓ x * f x)
      (fderiv ℂ g x - (ℓ x • fderiv ℂ f x + f x • ℓ)) x := fun x =>
    (hg x).hasFDerivAt.sub (ℓ.hasFDerivAt.mul (hf x).hasFDerivAt)
  have hGdiff : Differentiable ℂ fun x => g x - ℓ x * f x :=
    fun x => (hGd x).differentiableAt
  have hwr := mul_eq_mul_of_wronskian_eq_zero hf hGdiff hy₀ (fun x v => by
    rw [(hGd x).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    linear_combination hM v x)
  refine ⟨(g y₀ - ℓ y₀ * f y₀) / f y₀, ℓ, fun x => ?_⟩
  have hx := hwr x
  have hinv₀ : (f y₀)⁻¹ * f y₀ = 1 := inv_mul_cancel₀ hy₀
  rw [div_eq_mul_inv]
  linear_combination (f y₀)⁻¹ * hx - (g x - ℓ x * f x) * hinv₀

end TripleProduct

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (H : ThetaForm Λ)

/-- The derivative of the factor of automorphy `z ↦ exp (π H(z, u) + π/2 H(u, u))`. -/
theorem hasFDerivAt_factor (u x : Fin d → ℂ) :
    HasFDerivAt (H.factor u) (H.factor u x • ((π : ℂ) • H.left u)) x := by
  show HasFDerivAt (fun z => cexp ((π : ℂ) * H.left u z + π / 2 * H u u)) _ x
  exact (((H.left u).hasFDerivAt.const_mul (π : ℂ)).add_const _).cexp

/-- If `Dθ(x) v = (ℓ x + κ) θ x` for a nonzero theta function `θ`, then `ℓ u = π H(v, u)` for
`u ∈ Λ`. -/
theorem eq_of_fderiv_eq {θ : (Fin d → ℂ) → ℂ} (hθ : θ ∈ H.thetaSpace) (hθ0 : θ ≠ 0)
    {v : Fin d → ℂ} {κ : ℂ} {ℓ : (Fin d → ℂ) →L[ℂ] ℂ}
    (hℓ : ∀ x, fderiv ℂ θ x v = (ℓ x + κ) * θ x) {u : Fin d → ℂ} (hu : u ∈ Λ) :
    ℓ u = π * H v u := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hθ0
  have hfun : (fun x => θ (x + u)) = fun x => H.factor u x * θ x :=
    funext fun x => hθ.2 u hu x
  have hL : HasFDerivAt (fun x => θ (x + u)) (fderiv ℂ θ (x₀ + u)) x₀ :=
    (hasFDerivAt_comp_add_right u).2 (hθ.1 (x₀ + u)).hasFDerivAt
  have hR : HasFDerivAt (fun x => H.factor u x * θ x) _ x₀ :=
    (H.hasFDerivAt_factor u x₀).mul (hθ.1 x₀).hasFDerivAt
  have hD := hL.unique (by rw [hfun]; exact hR)
  have hDv := congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L v) hD
  simp only [add_apply, smul_apply, smul_eq_mul, left_apply] at hDv
  rw [hℓ, hℓ, hθ.2 u hu x₀, map_add] at hDv
  have hne : H.factor u x₀ * θ x₀ ≠ 0 := mul_ne_zero (H.factor_ne_zero u x₀) hx₀
  apply mul_left_cancel₀ hne
  linear_combination hDv

/-- If a complex linear form agrees with `π H(v, ·)` on `Λ`, then `v = 0`. -/
theorem eq_zero_of_forall_mem_eq [DiscreteTopology Λ] [IsZLattice ℝ Λ] {v : Fin d → ℂ}
    {ℓ : (Fin d → ℂ) →L[ℂ] ℂ} (hℓ : ∀ u ∈ Λ, ℓ u = π * H v u) : v = 0 := by
  let q : (Fin d → ℂ) →ₗ[ℝ] ℂ := ℓ.toLinearMap.restrictScalars ℝ - (π : ℝ) • H.rightReal v
  have hq : q = 0 := LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ))
    (fun u hu => by
      simp only [q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
        ContinuousLinearMap.coe_coe, LinearMap.zero_apply, rightReal, LinearMap.coe_mk,
        AddHom.coe_mk, Complex.real_smul, hℓ u hu, sub_self])
  have hall : ∀ u, ℓ u = π * H v u := fun u => by
    have hu := LinearMap.congr_fun hq u
    simp only [q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
      ContinuousLinearMap.coe_coe, LinearMap.zero_apply, rightReal, LinearMap.coe_mk,
      AddHom.coe_mk, Complex.real_smul] at hu
    exact sub_eq_zero.1 hu
  have h1 := hall (I • v)
  rw [map_smul, smul_eq_mul, H.map_smul_right, conj_I, hall v] at h1
  have h2 : (2 * π * I : ℂ) * H v v = 0 := by linear_combination h1
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact H.eq_zero_of_self_eq_zero ((mul_eq_zero.1 h2).resolve_left h2πI)

/-- **Separation of tangent vectors.** If all theta functions `φ` of `3 H` satisfy
`Dφ(z₀) v = c φ(z₀)`, then `v = 0`. -/
theorem eq_zero_of_forall_fderiv_eq_mul [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {z₀ v : Fin d → ℂ} {c : ℂ}
    (h : ∀ φ ∈ (H.scale 3 three_ne_zero).thetaSpace, fderiv ℂ φ z₀ v = c * φ z₀) :
    v = 0 := by
  obtain ⟨θ, hθ, hθ0⟩ := H.exists_mem_ne_zero
  have hd : Differentiable ℂ fun x => fderiv ℂ θ x v :=
    differentiableOn_univ.1 (differentiableOn_fderiv_apply isOpen_univ hθ.1.differentiableOn v)
  have htriple : ∀ x y,
      fderiv ℂ θ x v * θ y * θ (z₀ + z₀ + z₀ - x - y) +
        θ x * fderiv ℂ θ y v * θ (z₀ + z₀ + z₀ - x - y) +
        θ x * θ y * fderiv ℂ θ (z₀ + z₀ + z₀ - x - y) v =
      c * (θ x * θ y * θ (z₀ + z₀ + z₀ - x - y)) := by
    intro x y
    have hxy := h _ (H.tripleProduct_mem hθ (z₀ - x) (z₀ - y))
    have ha : HasFDerivAt (fun z => θ (z - (z₀ - x))) _ z₀ :=
      (hθ.1 (z₀ - (z₀ - x))).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const (z₀ - x))
    have hb : HasFDerivAt (fun z => θ (z - (z₀ - y))) _ z₀ :=
      (hθ.1 (z₀ - (z₀ - y))).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const (z₀ - y))
    have hab : HasFDerivAt (fun z => θ (z + (z₀ - x) + (z₀ - y))) _ z₀ :=
      (hθ.1 (z₀ + (z₀ - x) + (z₀ - y))).hasFDerivAt.comp z₀
        (((hasFDerivAt_id z₀).add_const (z₀ - x)).add_const (z₀ - y))
    have hφ : HasFDerivAt
        (fun z => θ (z - (z₀ - x)) * θ (z - (z₀ - y)) * θ (z + (z₀ - x) + (z₀ - y))) _ z₀ :=
      (ha.mul hb).mul hab
    rw [hφ.fderiv] at hxy
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Pi.mul_apply] at hxy
    rw [sub_sub_cancel, sub_sub_cancel,
      show z₀ + (z₀ - x) + (z₀ - y) = z₀ + z₀ + z₀ - x - y by abel] at hxy
    linear_combination hxy
  obtain ⟨κ, ℓ, hℓ⟩ := exists_eq_linear_add_mul_of_sum_eq hθ.1 hd hθ0 htriple
  exact H.eq_zero_of_forall_mem_eq (fun u hu => H.eq_of_fderiv_eq hθ hθ0 hℓ hu)

end ThetaForm

end Langlands.AbelianScheme
