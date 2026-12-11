import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.AdjointExponential
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Invariance of the Casimir tensor

Let `B` be a symmetric bilinear form on a module `M` and `e` a basis of `M` with
`B(e a, e b) = s a δ_{ab}` and `s a² = 1`. The tensor `∑ₐ sₐ eₐ ⊗ eₐ` is the inverse of `B`; it
is invariant under every linear map preserving `B`, and annihilated by every `B`-skew linear
map acting as a derivation. The first part of this file proves these facts in the form
`∑ₐ sₐ Φ(φ eₐ, φ eₐ) = ∑ₐ sₐ Φ(eₐ, eₐ)` and `∑ₐ sₐ (Φ(A eₐ, eₐ) + Φ(eₐ, A eₐ)) = 0` for every
bilinear map `Φ`.

The second part applies them to a Casimir form `B` of a real reductive group and a basis `Y` of
`𝔤` adapted to `B`: `B` is infinitesimally invariant (`B(⁅X, U⁆, V) + B(U, ⁅X, V⁆) = 0`,
differentiating `Ad(exp t X)`-invariance), hence so is its complexification on `𝔤_ℂ`, and the
tensor `∑ₐ sₐ (1 ⊗ Yₐ) ⊗ (1 ⊗ Yₐ)` of `𝔤_ℂ ⊗ 𝔤_ℂ` is `𝔤_ℂ`-invariant and invariant under the
base change of every real linear map preserving `B`, for instance `Ad(g)`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.CasimirTensor

variable {𝕜 : Type*} [CommRing 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  {P : Type*} [AddCommGroup P] [Module 𝕜 P] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {B : LinearMap.BilinForm 𝕜 M} {e : Module.Basis κ 𝕜 M} {s : κ → 𝕜}

/-- **Expansion in an adapted basis**: if `B(e a, e b) = s a δ_{ab}` with `s a² = 1`, then
`x = ∑ₐ sₐ B(x, eₐ) eₐ`. -/
theorem sum_smul_form_smul (hB : ∀ a b, B (e a) (e b) = if a = b then s a else 0)
    (hs : ∀ a, s a * s a = 1) (x : M) : ∑ a, (s a * B x (e a)) • e a = x := by
  have h : (∑ a, (s a • LinearMap.flip B (e a)).smulRight (e a) : M →ₗ[𝕜] M) = LinearMap.id := by
    refine e.ext fun b => ?_
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, hB, smul_eq_mul, LinearMap.id_apply]
    rw [Finset.sum_eq_single b (fun a _ hab => by simp [Ne.symm hab]) (by simp), ite_eq_left rfl,
      hs b, one_smul]
  simpa using LinearMap.congr_fun h x

/-- A bilinear map is determined by its values on an adapted basis:
`Φ(u, v) = ∑_{b,c} sᵦ B(u, eᵦ) s_c B(v, e_c) Φ(eᵦ, e_c)`. -/
theorem bilin_eq_sum (hB : ∀ a b, B (e a) (e b) = if a = b then s a else 0)
    (hs : ∀ a, s a * s a = 1) (Φ : M →ₗ[𝕜] M →ₗ[𝕜] P) (u v : M) :
    Φ u v = ∑ b, ∑ c, ((s b * B u (e b)) * (s c * B v (e c))) • Φ (e b) (e c) := by
  conv_lhs => rw [← sum_smul_form_smul hB hs u, ← sum_smul_form_smul hB hs v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ring

/-- **Invariance of `∑ₐ sₐ eₐ ⊗ eₐ` under isometries**: if `φ` preserves the symmetric form `B`
and has a right inverse `ψ`, then `∑ₐ sₐ Φ(φ eₐ, φ eₐ) = ∑ₐ sₐ Φ(eₐ, eₐ)` for every bilinear
map `Φ`. -/
theorem sum_smul_bilin_map (hsymm : ∀ u v, B u v = B v u)
    (hB : ∀ a b, B (e a) (e b) = if a = b then s a else 0) (hs : ∀ a, s a * s a = 1)
    (φ ψ : M →ₗ[𝕜] M) (hφψ : ∀ x, φ (ψ x) = x) (hφ : ∀ u v, B (φ u) (φ v) = B u v)
    (Φ : M →ₗ[𝕜] M →ₗ[𝕜] P) :
    ∑ a, s a • Φ (φ (e a)) (φ (e a)) = ∑ a, s a • Φ (e a) (e a) := by
  have h1 : ∀ a x, B (φ (e a)) x = B (ψ x) (e a) := fun a x => by
    rw [← hφ (ψ x), hφψ, hsymm]
  have hkey : ∀ b c, ∑ a, s a * B (φ (e a)) (e b) * B (φ (e a)) (e c) =
      if b = c then s b else 0 := by
    intro b c
    have h2 := congrArg (fun x => B x (ψ (e c))) (sum_smul_form_smul hB hs (ψ (e b)))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at h2
    have h3 : B (ψ (e b)) (ψ (e c)) = B (e b) (e c) := by rw [← hφ, hφψ, hφψ]
    rw [← hB, ← h3, ← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1, h1, hsymm (e a)]
  calc ∑ a, s a • Φ (φ (e a)) (φ (e a))
      = ∑ a, ∑ b, ∑ c, (s b * s c * (s a * B (φ (e a)) (e b) * B (φ (e a)) (e c))) •
          Φ (e b) (e c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [bilin_eq_sum hB hs Φ, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul]
        congr 1
        ring
    _ = ∑ b, ∑ c, (s b * s c * ∑ a, s a * B (φ (e a)) (e b) * B (φ (e a)) (e c)) •
          Φ (e b) (e c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_smul]
    _ = ∑ b, s b • Φ (e b) (e b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [hkey]
        rw [Finset.sum_eq_single b (fun c _ hcb => by simp [Ne.symm hcb]) (by simp)]
        rw [ite_eq_left rfl, hs b, one_mul]

/-- **Infinitesimal invariance of `∑ₐ sₐ eₐ ⊗ eₐ`**: if `A` is skew for the symmetric form `B`,
then `∑ₐ sₐ (Φ(A eₐ, eₐ) + Φ(eₐ, A eₐ)) = 0` for every bilinear map `Φ`. -/
theorem sum_smul_bilin_derivation (hsymm : ∀ u v, B u v = B v u)
    (hB : ∀ a b, B (e a) (e b) = if a = b then s a else 0) (hs : ∀ a, s a * s a = 1)
    (A : M →ₗ[𝕜] M) (hA : ∀ u v, B (A u) v + B u (A v) = 0) (Φ : M →ₗ[𝕜] M →ₗ[𝕜] P) :
    ∑ a, s a • (Φ (A (e a)) (e a) + Φ (e a) (A (e a))) = 0 := by
  have hexp : ∀ a, A (e a) = ∑ b, (s b * B (A (e a)) (e b)) • e b := fun a =>
    (sum_smul_form_smul hB hs _).symm
  have h1 : ∑ a, s a • Φ (A (e a)) (e a) =
      ∑ a, ∑ b, (s a * (s b * B (A (e a)) (e b))) • Φ (e b) (e a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hexp a]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
  have h2 : ∑ a, s a • Φ (e a) (A (e a)) =
      ∑ a, ∑ b, (s a * (s b * B (A (e a)) (e b))) • Φ (e a) (e b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hexp a]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [h1, h2, Finset.sum_comm (f := fun a b => (s a * (s b * B (A (e a)) (e b))) • Φ (e a) (e b)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← add_smul]
  have h3 : B (A (e b)) (e a) = -B (A (e a)) (e b) := by
    rw [eq_neg_iff_add_eq_zero, hsymm (A (e a))]
    exact hA (e b) (e a)
  rw [h3]
  have : s a * (s b * B (A (e a)) (e b)) + s b * (s a * -B (A (e a)) (e b)) = 0 := by ring
  rw [this, zero_smul]

end Langlands.CasimirTensor

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.CasimirTensor

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Infinitesimal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- **Infinitesimal invariance of a Casimir form**: `B(⁅X, U⁆, V) + B(U, ⁅X, V⁆) = 0`. It is the
derivative at `t = 0` of `B(Ad(exp t X) U, Ad(exp t X) V) = B(U, V)`. -/
theorem CasimirForm.form_lie_add_form_lie (B : R.CasimirForm) (X U V : R.lieAlgebra) :
    B.form ⁅X, U⁆ V + B.form U ⁅X, V⁆ = 0 := by
  let Bc : R.lieAlgebra →L[ℝ] R.lieAlgebra →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (R.lieAlgebra →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ B.form)
  have hBc : ∀ x y, Bc x y = B.form x y := fun _ _ => rfl
  have h := Bc.hasDerivAt_of_bilinear (fun _ => R.hasDerivAt_adjoint_exp_smul_apply X U 0)
    (fun _ => R.hasDerivAt_adjoint_exp_smul_apply X V 0)
  have hconst : (fun t : ℝ => Bc (R.adjoint (R.exp (t • X)) U) (R.adjoint (R.exp (t • X)) V)) =
      fun _ => B.form U V := funext fun t => by rw [hBc, B.adjoint_invariant]
  rw [hconst] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) (B.form U V))
  simp only [zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq, hBc] at h0
  rw [add_comm]
  exact h0

end Infinitesimal

variable (B : R.CasimirForm)

/-- The complexified Casimir form `B_ℂ` on `𝔤_ℂ` is symmetric. -/
theorem CasimirForm.baseChange_symm (x y : R.complexLieAlgebra) :
    B.form.baseChange ℂ x y = B.form.baseChange ℂ y x :=
  (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.1 B.isSymm)).eq x y

/-- **Infinitesimal invariance of `B_ℂ`**: `B_ℂ(⁅x, u⁆, v) + B_ℂ(u, ⁅x, v⁆) = 0` on `𝔤_ℂ`. -/
theorem CasimirForm.baseChange_lie_add_lie (x u v : R.complexLieAlgebra) :
    B.form.baseChange ℂ ⁅x, u⁆ v + B.form.baseChange ℂ u ⁅x, v⁆ = 0 := by
  have hla : ∀ y z z' : R.complexLieAlgebra, ⁅y, z + z'⁆ = ⁅y, z⁆ + ⁅y, z'⁆ :=
    fun y z z' => LieRing.lie_add y z z'
  have hal : ∀ y y' z : R.complexLieAlgebra, ⁅y + y', z⁆ = ⁅y, z⁆ + ⁅y', z⁆ :=
    fun y y' z => LieRing.add_lie y y' z
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [hal, map_add, LinearMap.add_apply]
    linear_combination hx + hx'
  | tmul a X =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' =>
      simp only [hla, map_add, LinearMap.add_apply]
      linear_combination hu + hu'
    | tmul b U =>
      induction v using TensorProduct.inductionOn with
      | add v v' hv hv' =>
        simp only [hla, map_add]
        linear_combination hv + hv'
      | tmul c V =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
          LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          show b * (a * c) = a * b * c by ring, ← add_smul, B.form_lie_add_form_lie, zero_smul]

/-- **Base change of an isometry**: if `f` preserves `B`, then `f_ℂ` preserves `B_ℂ`. -/
theorem CasimirForm.baseChange_map_map {f : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra}
    (hf : ∀ X Y, B.form (f X) (f Y) = B.form X Y) (x y : R.complexLieAlgebra) :
    B.form.baseChange ℂ (f.baseChange ℂ x) (f.baseChange ℂ y) = B.form.baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a X =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b Y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hf]

variable {B}

/-- **An adapted basis stays adapted after complexification**: `B_ℂ(1 ⊗ Yₐ, 1 ⊗ Y_b) = sₐ δₐ_b`. -/
theorem CasimirForm.IsAdaptedBasis.baseChange {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    {s' : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s') (a b : Fin N) :
    B.form.baseChange ℂ (Y.baseChange ℂ a) (Y.baseChange ℂ b) =
      if a = b then (s' a : ℂ) else 0 := by
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul, hY.1 a b]
  split_ifs <;> simp

/-- The signs of an adapted basis, viewed in `ℂ`, still square to `1`. -/
theorem CasimirForm.IsAdaptedBasis.complex_sign_mul_self {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s')
    (a : Fin N) : (s' a : ℂ) * s' a = 1 := by
  rw [← Complex.ofReal_mul, hY.2 a, Complex.ofReal_one]

/-- **The Casimir tensor is `𝔤_ℂ`-invariant**: for `x ∈ 𝔤_ℂ`,
`∑ₐ (⁅x, sₐ (1 ⊗ Yₐ)⁆ ⊗ (1 ⊗ Yₐ) + sₐ (1 ⊗ Yₐ) ⊗ ⁅x, 1 ⊗ Yₐ⁆) = 0` in `𝔤_ℂ ⊗_ℂ 𝔤_ℂ`. -/
theorem CasimirForm.IsAdaptedBasis.sum_lie_tmul_add {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s')
    (x : R.complexLieAlgebra) :
    ∑ a, (⁅x, (s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)⁆ ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℝ] Y a) +
      ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) ⊗ₜ[ℂ] ⁅x, (1 : ℂ) ⊗ₜ[ℝ] Y a⁆) = 0 := by
  have h := Langlands.CasimirTensor.sum_smul_bilin_derivation (B.baseChange_symm) hY.baseChange
    hY.complex_sign_mul_self (LieAlgebra.ad ℂ R.complexLieAlgebra x)
    (fun u v => B.baseChange_lie_add_lie x u v)
    (TensorProduct.mk ℂ R.complexLieAlgebra R.complexLieAlgebra)
  simp only [Module.Basis.baseChange_apply, TensorProduct.mk_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ⁅x, (s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)⁆ =
      (s' a : ℂ) • LieAlgebra.ad ℂ R.complexLieAlgebra x ((1 : ℂ) ⊗ₜ[ℝ] Y a) :=
    map_smul (LieAlgebra.ad ℂ R.complexLieAlgebra x) _ _
  have h2 : ⁅x, (1 : ℂ) ⊗ₜ[ℝ] Y a⁆ = LieAlgebra.ad ℂ R.complexLieAlgebra x ((1 : ℂ) ⊗ₜ[ℝ] Y a) :=
    rfl
  rw [h1, h2, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← smul_add]

/-- The Casimir tensor is symmetric. -/
theorem sum_smul_tmul_symm {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ) :
    ∑ a, ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℝ] Y a) =
      ∑ a, ((1 : ℂ) ⊗ₜ[ℝ] Y a) ⊗ₜ[ℂ] ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.smul_tmul]

/-- **The Casimir tensor is invariant under isometries of `B`**: if the real linear map `f`
preserves `B` and has a right inverse `h`, then for every complex bilinear map `Φ` on `𝔤_ℂ`,
`∑ₐ sₐ Φ(1 ⊗ f Yₐ, 1 ⊗ f Yₐ) = ∑ₐ sₐ Φ(1 ⊗ Yₐ, 1 ⊗ Yₐ)`. -/
theorem CasimirForm.IsAdaptedBasis.sum_smul_bilin_map {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s')
    {P : Type*} [AddCommGroup P] [Module ℂ P]
    (f h : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hfh : ∀ X, f (h X) = X)
    (hf : ∀ X Y, B.form (f X) (f Y) = B.form X Y)
    (Φ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra →ₗ[ℂ] P) :
    ∑ a, (s' a : ℂ) • Φ ((1 : ℂ) ⊗ₜ[ℝ] f (Y a)) ((1 : ℂ) ⊗ₜ[ℝ] f (Y a)) =
      ∑ a, (s' a : ℂ) • Φ ((1 : ℂ) ⊗ₜ[ℝ] Y a) ((1 : ℂ) ⊗ₜ[ℝ] Y a) := by
  have hfh' : ∀ x : R.complexLieAlgebra, f.baseChange ℂ (h.baseChange ℂ x) = x := by
    intro x
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show f ∘ₗ h = LinearMap.id from LinearMap.ext hfh, LinearMap.baseChange_id,
      LinearMap.id_apply]
  have H := Langlands.CasimirTensor.sum_smul_bilin_map (B.baseChange_symm) hY.baseChange
    hY.complex_sign_mul_self (f.baseChange ℂ) (h.baseChange ℂ) hfh' (B.baseChange_map_map hf) Φ
  simpa only [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul] using H

/-- **The Casimir tensor is `Ad(G)`-invariant**: for every complex bilinear map `Φ` on `𝔤_ℂ`
and `g ∈ G`, `∑ₐ sₐ Φ(Ad(g)(1 ⊗ Yₐ), Ad(g)(1 ⊗ Yₐ)) = ∑ₐ sₐ Φ(1 ⊗ Yₐ, 1 ⊗ Yₐ)`. -/
theorem CasimirForm.IsAdaptedBasis.sum_smul_bilin_complexAdjoint {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s')
    {P : Type*} [AddCommGroup P] [Module ℂ P] (g : G)
    (Φ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra →ₗ[ℂ] P) :
    ∑ a, (s' a : ℂ) • Φ (R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] Y a))
        (R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] Y a)) =
      ∑ a, (s' a : ℂ) • Φ ((1 : ℂ) ⊗ₜ[ℝ] Y a) ((1 : ℂ) ⊗ₜ[ℝ] Y a) := by
  simp only [complexAdjoint_tmul]
  exact hY.sum_smul_bilin_map (R.adjoint g).toLinearMap (R.adjoint g⁻¹).toLinearMap
    (fun X => by simp)
    (fun X Y => B.adjoint_invariant g X Y) Φ

end Langlands.RealReductive.RealReductiveGroup
