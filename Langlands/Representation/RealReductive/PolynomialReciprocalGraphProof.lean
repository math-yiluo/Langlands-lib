import Langlands.Representation.RealReductive.PolynomialReciprocalGraphStatement
import Langlands.Representation.RealReductive.PolynomialCoordinatesProof
import Mathlib.Analysis.Calculus.ImplicitContDiff

open scoped Topology
set_option autoImplicit false

namespace Langlands.RealReductive
namespace ReciprocalSteps

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  {n : ℕ} (S : ReciprocalSteps A n)

local notation "X" => A × (Fin n → ℂ)

omit [FiniteDimensional ℂ A] in
theorem op_step (i : Fin n) : S.op (i.val + 1) =
    fun x => S.factor i (x.2 i) * S.op i.val x := by rw [op, dite_eq_left i.isLt]

private noncomputable def arg (i : Fin n) : X →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ A (Fin n → ℂ))

private theorem polynomial_op (k : ℕ) : HasPolynomialCoordinates (S.op k) := by
  let : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  induction k with
  | zero => exact HasPolynomialCoordinates.linear (LinearMap.fst ℝ A (Fin n → ℂ))
  | succ k ih =>
    rw [op]
    split
    · rename_i h
      let i : Fin n := ⟨k, h⟩
      have ha := HasPolynomialCoordinates.linear ((arg (A := A) i).toLinearMap.restrictScalars ℝ)
      exact ((S.polynomial i).comp ha).bilinear ((LinearMap.mul ℂ A).restrictScalars₁₂ ℝ ℝ) ih
    · exact ih

private theorem polynomial_param (i : Fin n) : HasPolynomialCoordinates (fun x => S.param x i) :=
  ((S.polynomial_op i.val).post ((S.read i).restrictScalars ℝ)).add (.const (S.offset i))

private theorem polynomial_residual : HasPolynomialCoordinates S.residual := by
  apply HasPolynomialCoordinates.pi
  intro i
  have ha := HasPolynomialCoordinates.linear ((arg (A := A) i).toLinearMap.restrictScalars ℝ)
  unfold residual
  by_cases h : S.reciprocal i = true
  · simp only [ite_eq_left h]
    exact ((S.polynomial_param i).mul ha).sub (.const 1)
  · simp only [ite_eq_right h]
    exact ha.sub (S.polynomial_param i)

variable (x v : A × (Fin n → ℂ))

omit [FiniteDimensional ℂ A] in
private theorem smooth_op (k : ℕ) : ContDiffAt ℂ 1 (S.op k) x := by
  induction k with
  | zero => exact contDiffAt_fst
  | succ k ih =>
    rw [op]
    split
    · rename_i h
      let i : Fin n := ⟨k, h⟩
      exact ((S.smooth i _).comp x (arg (A := A) i).contDiff.contDiffAt).mul ih
    · exact ih

private theorem smooth_param : ContDiffAt ℂ 1 S.param x := by
  apply contDiffAt_pi.mpr
  intro i
  exact ((S.read i).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (S.smooth_op x i.val)).add contDiffAt_const

private theorem smooth_residual : ContDiffAt ℂ 1 S.residual x := by
  apply contDiffAt_pi.mpr
  intro i
  have hp := contDiffAt_pi.mp (S.smooth_param x) i
  have ha : ContDiffAt ℂ 1 (arg i) x := (arg (A := A) i).contDiff.contDiffAt
  unfold residual
  by_cases h : S.reciprocal i = true
  · simp only [ite_eq_left h]
    exact (hp.mul ha).sub contDiffAt_const
  · simp only [ite_eq_right h]
    exact ha.sub hp

private theorem variation (i : Fin n) :
    fderiv ℂ S.param x v i = S.read i (fderiv ℂ (S.op i.val) x v) := by
  have h := (S.smooth_op x i.val).differentiableAt one_ne_zero
  have e := ((S.read i).toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt).add_const
    (S.offset i)
  have he : fderiv ℂ (fun y => S.param y i) x = _ := e.fderiv
  rw [fderiv_apply ((S.smooth_param x).differentiableAt one_ne_zero)] at he
  exact DFunLike.congr_fun he v

private theorem arg_zero (hx : S.residual x = 0) (hv : fderiv ℂ S.residual x v = 0)
    (i : Fin n) (hp : fderiv ℂ S.param x v i = 0) : v.2 i = 0 := by
  have hp' : fderiv ℂ (fun y => S.param y i) x v = 0 := by
    rw [fderiv_apply ((S.smooth_param x).differentiableAt one_ne_zero)]
    exact hp
  have dh := (contDiffAt_pi.mp (S.smooth_param x) i).differentiableAt one_ne_zero
  have da : DifferentiableAt ℂ (arg i) x := (arg (A := A) i).differentiableAt
  have dr : fderiv ℂ (fun y => S.residual y i) x v = 0 := by
    rw [fderiv_apply ((S.smooth_residual x).differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, hv, map_zero]
  unfold residual at dr
  by_cases h : S.reciprocal i = true
  · have he : S.param x i * x.2 i = 1 := by
      simpa only [residual, ite_eq_left h, Pi.zero_apply, sub_eq_zero] using congrFun hx i
    simp only [ite_eq_left h] at dr
    have e := (dh.hasFDerivAt.mul da.hasFDerivAt).sub_const 1
    have he' : fderiv ℂ (fun y : X => S.param y i * y.2 i - 1) x = _ := e.fderiv
    rw [he', add_apply, smul_apply,
      smul_apply, hp', smul_zero, add_zero,
      ContinuousLinearMap.fderiv] at dr
    exact (mul_eq_zero.mp dr).resolve_left (left_ne_zero_of_mul_eq_one he)
  · simp only [ite_eq_right h] at dr
    have e := da.hasFDerivAt.sub dh.hasFDerivAt
    have he' : fderiv ℂ (fun y : X => y.2 i - S.param y i) x = _ := e.fderiv
    rw [he', sub_apply, hp', sub_zero, ContinuousLinearMap.fderiv] at dr
    exact dr

omit [FiniteDimensional ℂ A] in
private theorem propagate (i : Fin n) (ha : v.2 i = 0) :
    fderiv ℂ (S.op (i.val + 1)) x v = S.factor i (x.2 i) * fderiv ℂ (S.op i.val) x v := by
  have dm := (S.smooth i _).differentiableAt one_ne_zero |>.comp x (arg (A := A) i).differentiableAt
  have ho : fderiv ℂ (S.factor i ∘ arg i) x v = 0 := by
    rw [fderiv_comp x ((S.smooth i _).differentiableAt one_ne_zero) (arg (A := A) i).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, show arg i v = 0 from ha, map_zero]
  rw [S.op_step]
  change fderiv ℂ (fun y => (S.factor i ∘ arg i) y * S.op i.val y) x v = _
  rw [fderiv_fun_mul' dm ((S.smooth_op x i.val).differentiableAt one_ne_zero),
    add_apply, smul_apply,
    smul_apply, ho, smul_zero, add_zero]
  rfl

omit [FiniteDimensional ℂ A] in
private theorem start : fderiv ℂ (S.op 0) x v = v.1 := by
  change fderiv ℂ (ContinuousLinearMap.fst ℂ A (Fin n → ℂ)) x v = v.1
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem vertical (hx : S.residual x = 0) (hv : fderiv ℂ S.residual x v = 0)
    (hz : v.1 = 0) : v.2 = 0 := by
  have h : ∀ k ≤ n, fderiv ℂ (S.op k) x v = 0 := by
    intro k hk
    induction k with
    | zero => exact (S.start x v).trans hz
    | succ k ih =>
      have he := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      have hp : fderiv ℂ S.param x v i = 0 := by
        rw [S.variation, show fderiv ℂ (S.op i.val) x v = 0 from he, map_zero]
      rw [S.propagate x v i (S.arg_zero x v hx hv i hp), he, mul_zero]
  funext i
  apply S.arg_zero x v hx hv i
  rw [S.variation, h i.val i.isLt.le, map_zero]

private theorem invertible (hx : S.residual x = 0) :
    (fderiv ℂ S.residual x ∘L .inr ℂ A (Fin n → ℂ)).IsInvertible := by
  let L := fderiv ℂ S.residual x ∘L .inr ℂ A (Fin n → ℂ)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    exact S.vertical x (0, b) hx hb rfl
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

end ReciprocalSteps

theorem polynomialReciprocalGraph (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] : PolynomialReciprocalGraphStatement A := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  intro n S
  refine ⟨S.polynomial_residual, HasPolynomialCoordinates.pi S.polynomial_param, ?_⟩
  intro x hx
  have h := S.smooth_residual x
  have e := S.invertible x hx
  refine ⟨h, S.smooth_param x, ⟨h.implicitFunction one_ne_zero e,
    h.implicitFunction_apply_self one_ne_zero e, h.contDiffAt_implicitFunction one_ne_zero e,
    ?_⟩, ?_⟩
  · exact (h.eventually_apply_implicitFunction one_ne_zero e).mono fun _ ht => ht.trans hx
  · intro v hv
    exact ⟨S.vertical x v hx hv, S.start x v, fun i => ⟨S.variation x v i,
      fun hp => S.propagate x v i (S.arg_zero x v hx hv i hp)⟩⟩

end Langlands.RealReductive
