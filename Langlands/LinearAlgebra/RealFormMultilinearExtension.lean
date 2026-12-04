import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Complex.Module

/-! # Complex multilinear extension from a real form -/

noncomputable section

set_option autoImplicit false

namespace Langlands

open Complex

/-- A real form of a complex module: a real-linear map `incl : S → M` with real-linear
real and imaginary parts `re, im : M → S` such that `x = incl (re x) + i incl (im x)` and
`incl s + i incl t` has real part `s` and imaginary part `t`. -/
structure ComplexRealForm (S M : Type*) [AddCommGroup S] [Module ℝ S] [AddCommGroup M]
    [Module ℝ M] [Module ℂ M] where
  /-- The inclusion of the real form. -/
  incl : S →ₗ[ℝ] M
  /-- The real part. -/
  re : M →ₗ[ℝ] S
  /-- The imaginary part. -/
  im : M →ₗ[ℝ] S
  incl_re_add_I_smul_incl_im : ∀ x, incl (re x) + I • incl (im x) = x
  re_incl : ∀ s, re (incl s) = s
  im_incl : ∀ s, im (incl s) = 0
  re_I_smul_incl : ∀ s, re (I • incl s) = 0
  im_I_smul_incl : ∀ s, im (I • incl s) = s

namespace ComplexRealForm

variable {S M : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup M] [Module ℝ M] [Module ℂ M]
  (P : ComplexRealForm S M)

theorem re_I_smul (x : M) : P.re (I • x) = -P.im x := by
  conv_lhs => rw [← P.incl_re_add_I_smul_incl_im x]
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, map_add, map_neg, P.re_I_smul_incl,
    P.re_incl, zero_add]

theorem im_I_smul (x : M) : P.im (I • x) = P.re x := by
  conv_lhs => rw [← P.incl_re_add_I_smul_incl_im x]
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, map_add, map_neg, P.im_I_smul_incl,
    P.im_incl, neg_zero, add_zero]

/-- Every complex multilinear map is determined by its values on real tuples:
`F x = ∑ₛ iⁿ⁽ˢᶜ⁾ F(incl ∘ (re x on s, im x off s))`. -/
theorem multilinear_apply_eq_sum {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N]
    [Module ℂ N] (F : MultilinearMap ℂ (fun _ : ι => M) N) (x : ι → M) :
    F x = ∑ s : Finset ι, I ^ sᶜ.card •
      F (fun k => P.incl (s.piecewise (fun k => P.re (x k)) (fun k => P.im (x k)) k)) := by
  have hx : x = (fun k => P.incl (P.re (x k))) + fun k => I • P.incl (P.im (x k)) := by
    funext k
    exact (P.incl_re_add_I_smul_incl_im (x k)).symm
  conv_lhs => rw [hx, F.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : s.piecewise (fun k => P.incl (P.re (x k))) (fun k => I • P.incl (P.im (x k))) =
      sᶜ.piecewise
        (fun k => I • P.incl (s.piecewise (fun k => P.re (x k)) (fun k => P.im (x k)) k))
        (fun k => P.incl (s.piecewise (fun k => P.re (x k)) (fun k => P.im (x k)) k)) := by
    funext k
    by_cases hk : k ∈ s
    · have hk' : k ∉ sᶜ := by simpa using hk
      simp only [Finset.piecewise_eq_of_mem _ _ _ hk, Finset.piecewise_eq_of_notMem _ _ _ hk']
    · have hk' : k ∈ sᶜ := by simpa using hk
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hk, Finset.piecewise_eq_of_mem _ _ _ hk']
  rw [hw, F.map_piecewise_smul, Finset.prod_const]

/-- Two complex multilinear maps agreeing on real tuples are equal. -/
theorem multilinear_ext {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N]
    [Module ℂ N] {F F' : MultilinearMap ℂ (fun _ : ι => M) N}
    (h : ∀ y : ι → S, F (fun k => P.incl (y k)) = F' (fun k => P.incl (y k))) : F = F' := by
  ext x
  rw [P.multilinear_apply_eq_sum F, P.multilinear_apply_eq_sum F']
  exact Finset.sum_congr rfl fun s _ => by rw [h]

/-- A complex multilinear map whose values on real tuples lie in a submodule takes all its
values there. -/
theorem multilinear_mem {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N]
    [Module ℂ N] (F : MultilinearMap ℂ (fun _ : ι => M) N) (T : Submodule ℂ N)
    (h : ∀ y : ι → S, F (fun k => P.incl (y k)) ∈ T) (x : ι → M) : F x ∈ T := by
  rw [P.multilinear_apply_eq_sum F]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (h _)

/-- A complex multilinear map vanishes on tuples with one entry in a complex submodule whose
real and imaginary parts lie in a set where the real restriction vanishes. -/
theorem multilinear_eq_zero {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N]
    [Module ℂ N] (F : MultilinearMap ℂ (fun _ : ι => M) N) {k : Set M} {kS : Set S}
    (hre : ∀ x ∈ k, P.re x ∈ kS) (him : ∀ x ∈ k, P.im x ∈ kS)
    (h : ∀ (y : ι → S) (i : ι), y i ∈ kS → F (fun k => P.incl (y k)) = 0) (x : ι → M) (i : ι)
    (hx : x i ∈ k) : F x = 0 := by
  rw [P.multilinear_apply_eq_sum F]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [h _ i, smul_zero]
  by_cases hi : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact hre _ hx
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact him _ hx

section Extension

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [Module ℂ N] [IsScalarTower ℝ ℂ N]

private theorem ofReal_smul' {A : Type*} [AddCommGroup A] [Module ℝ A] [Module ℂ A]
    [IsScalarTower ℝ ℂ A] (r : ℝ) (a : A) : (r : ℂ) • a = r • a :=
  algebraMap_smul ℂ r a

/-- A real-linear map commuting with multiplication by `i` is complex-linear. -/
def complexLinearOfI {A B : Type*} [AddCommGroup A] [Module ℝ A] [Module ℂ A]
    [IsScalarTower ℝ ℂ A] [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]
    (f : A →ₗ[ℝ] B) (hf : ∀ a, f (I • a) = I • f a) : A →ₗ[ℂ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c a := by
    have hc : c • a = c.re • a + c.im • (I • a) := by
      rw [← ofReal_smul', ← ofReal_smul', smul_smul, ← add_smul, re_add_im]
    have hc' : c • f a = c.re • f a + c.im • (I • f a) := by
      rw [← ofReal_smul', ← ofReal_smul', smul_smul, ← add_smul, re_add_im]
    rw [RingHom.id_apply, hc, hc', map_add, f.map_smul, f.map_smul, hf]

/-- The complex-linear extension `x ↦ g (re x) + i g (im x)` of a real-linear map. -/
def linearExtend {B : Type*} [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]
    [IsScalarTower ℝ ℂ M] (g : S →ₗ[ℝ] B) : M →ₗ[ℂ] B :=
  complexLinearOfI
    { toFun := fun x => g (P.re x) + I • g (P.im x)
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun r x => by
        simp only [map_smul, RingHom.id_apply, smul_add]
        rw [smul_comm r I] }
    (fun x => by
      change g (P.re (I • x)) + I • g (P.im (I • x)) = I • (g (P.re x) + I • g (P.im x))
      rw [P.re_I_smul, P.im_I_smul, map_neg, smul_add, smul_smul, I_mul_I, neg_one_smul]
      abel)

theorem linearExtend_apply {B : Type*} [AddCommGroup B] [Module ℝ B] [Module ℂ B]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ M] (g : S →ₗ[ℝ] B) (x : M) :
    P.linearExtend g x = g (P.re x) + I • g (P.im x) := rfl

theorem linearExtend_incl {B : Type*} [AddCommGroup B] [Module ℝ B] [Module ℂ B]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ M] (g : S →ₗ[ℝ] B) (s : S) :
    P.linearExtend g (P.incl s) = g s := by
  rw [linearExtend_apply, P.re_incl, P.im_incl, map_zero, smul_zero, add_zero]

variable [IsScalarTower ℝ ℂ M]

omit [Module ℝ M] [IsScalarTower ℝ ℂ M] in
/-- Complex multilinear maps into `N` form a real module through the complex one. -/
private theorem multilinearMap_isScalarTower {ι : Type*} :
    IsScalarTower ℝ ℂ (MultilinearMap ℂ (fun _ : ι => M) N) :=
  ⟨fun r c f => MultilinearMap.ext fun x => smul_assoc r c (f x)⟩

attribute [local instance] multilinearMap_isScalarTower

omit [Module ℂ N] [IsScalarTower ℝ ℂ N] in
private theorem curryLeft_add {q : ℕ} (f f' : MultilinearMap ℝ (fun _ : Fin (q + 1) => S) N) :
    (f + f').curryLeft = f.curryLeft + f'.curryLeft := rfl

omit [Module ℂ N] [IsScalarTower ℝ ℂ N] in
private theorem curryLeft_smul {q : ℕ} (r : ℝ) (f : MultilinearMap ℝ (fun _ : Fin (q + 1) => S) N) :
    (r • f).curryLeft = r • f.curryLeft := rfl

/-- The complex multilinear extension of a real multilinear map, by currying. -/
def multilinearExtend : (q : ℕ) →
    MultilinearMap ℝ (fun _ : Fin q => S) N →ₗ[ℝ] MultilinearMap ℂ (fun _ : Fin q => M) N
  | 0 =>
    { toFun := fun f => MultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => M) (f Fin.elim0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | q + 1 =>
    { toFun := fun f => LinearMap.uncurryLeft (P.linearExtend ((multilinearExtend q).comp
        f.curryLeft))
      map_add' := fun f f' => by
        ext x
        simp only [LinearMap.uncurryLeft_apply, linearExtend_apply, LinearMap.comp_apply,
          curryLeft_add, LinearMap.add_apply, map_add, add_apply, smul_add, smul_apply]
        abel
      map_smul' := fun r f => by
        ext x
        simp only [LinearMap.uncurryLeft_apply, linearExtend_apply, LinearMap.comp_apply,
          curryLeft_smul, LinearMap.smul_apply, map_smul, smul_apply, smul_add, add_apply,
          RingHom.id_apply]
        rw [smul_comm r I] }

theorem multilinearExtend_apply_incl {q : ℕ} (f : MultilinearMap ℝ (fun _ : Fin q => S) N)
    (y : Fin q → S) : P.multilinearExtend q f (fun k => P.incl (y k)) = f y := by
  induction q with
  | zero =>
    change f Fin.elim0 = f y
    rw [Subsingleton.elim y Fin.elim0]
  | succ q ih =>
    change P.linearExtend ((P.multilinearExtend q).comp f.curryLeft) (P.incl (y 0))
      (Fin.tail fun k => P.incl (y k)) = f y
    rw [linearExtend_incl, LinearMap.comp_apply]
    change P.multilinearExtend q (f.curryLeft (y 0)) (fun k => P.incl (Fin.tail y k)) = f y
    rw [ih, MultilinearMap.curryLeft_apply, Fin.cons_self_tail]

/-- The complex alternating extension of a real alternating map. -/
def alternatingExtend {q : ℕ} (f : S [⋀^Fin q]→ₗ[ℝ] N) : M [⋀^Fin q]→ₗ[ℂ] N :=
  { P.multilinearExtend q f.toMultilinearMap with
    map_eq_zero_of_eq' := fun x i j hx hij => by
      let F := P.multilinearExtend q f.toMultilinearMap
      have hswap : F.domDomCongr (Equiv.swap i j) = -F := by
        refine P.multilinear_ext fun y => ?_
        rw [MultilinearMap.domDomCongr_apply, neg_apply]
        change F (fun k => P.incl ((y ∘ Equiv.swap i j) k)) = -F (fun k => P.incl (y k))
        rw [P.multilinearExtend_apply_incl, P.multilinearExtend_apply_incl]
        exact f.map_swap y hij
      have hx' : (fun k => x (Equiv.swap i j k)) = x := by
        funext k
        by_cases hki : k = i
        · rw [hki, Equiv.swap_apply_left, hx]
        · by_cases hkj : k = j
          · rw [hkj, Equiv.swap_apply_right, hx]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have h := congrArg (fun G : MultilinearMap ℂ (fun _ : Fin q => M) N => G x) hswap
      simp only [MultilinearMap.domDomCongr_apply, neg_apply, hx'] at h
      change F x = 0
      have h2 : (2 : ℂ) • F x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero }

theorem alternatingExtend_apply_incl {q : ℕ} (f : S [⋀^Fin q]→ₗ[ℝ] N) (y : Fin q → S) :
    P.alternatingExtend f (fun k => P.incl (y k)) = f y :=
  P.multilinearExtend_apply_incl f.toMultilinearMap y

omit [IsScalarTower ℝ ℂ M] in
/-- Two complex alternating maps agreeing on real tuples are equal. -/
theorem alternating_ext {ι N' : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N']
    [Module ℂ N'] {F F' : M [⋀^ι]→ₗ[ℂ] N'}
    (h : ∀ y : ι → S, F (fun k => P.incl (y k)) = F' (fun k => P.incl (y k))) : F = F' :=
  AlternatingMap.coe_multilinearMap_injective (P.multilinear_ext h)

/-- The alternating extension as a complex-linear map. -/
def alternatingExtendₗ (q : ℕ) : (S [⋀^Fin q]→ₗ[ℝ] N) →ₗ[ℂ] (M [⋀^Fin q]→ₗ[ℂ] N) where
  toFun := P.alternatingExtend
  map_add' f f' := P.alternating_ext fun y => by
    simp only [add_apply, alternatingExtend_apply_incl]
  map_smul' c f := P.alternating_ext fun y => by
    simp only [smul_apply, alternatingExtend_apply_incl, RingHom.id_apply]

theorem alternatingExtendₗ_apply_incl {q : ℕ} (f : S [⋀^Fin q]→ₗ[ℝ] N) (y : Fin q → S) :
    P.alternatingExtendₗ q f (fun k => P.incl (y k)) = f y :=
  P.alternatingExtend_apply_incl f y

end Extension

end ComplexRealForm

end Langlands
