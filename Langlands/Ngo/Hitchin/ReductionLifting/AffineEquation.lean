import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.Abel

/-! # Faithfully flat descent of solutions of affine-linear equations -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Ngo.Hitchin.ReductionLifting

section Linear

variable {R B M N M' N' : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module R M] [Module R N] [Module R M'] [Module R N']
  [Module B M'] [Module B N'] [IsScalarTower R B M'] [IsScalarTower R B N']

/-- A linear equation already having a solution after faithfully flat extension
of scalars has a solution over the ground ring. -/
theorem solve_linear [Module.FaithfullyFlat R B]
    {p : M →ₗ[R] M'} {q : N →ₗ[R] N'} (hp : IsBaseChange B p) (hq : IsBaseChange B q)
    (d : M →ₗ[R] N) (d' : M' →ₗ[B] N') (hd : ∀ x, d' (p x) = q (d x))
    (z : N) (x' : M') (hx' : d' x' = q z) : ∃ x, d x = z := by
  let Q := N ⧸ LinearMap.range d
  let u := (TensorProduct.mk R B Q 1).comp (LinearMap.range d).mkQ
  have he : (hq.lift u).comp d' = 0 := by
    apply hp.algHom_ext
    intro x
    rw [LinearMap.comp_apply, hd, hq.lift_eq, LinearMap.zero_apply]
    change TensorProduct.mk R B Q 1 ((LinearMap.range d).mkQ (d x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self d x),
      map_zero]
  have h := DFunLike.congr_fun he x'
  rw [LinearMap.comp_apply, hx', hq.lift_eq, LinearMap.zero_apply] at h
  have hz : (LinearMap.range d).mkQ z = 0 :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) Q
      (h.trans (map_zero _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

/-- The linear part of an affine map expressed in coordinates based at zero. -/
def linearPart (L : M → N)
    (hL : ∀ x y : M, ∀ a b : R, L (a • x + b • y) =
      L 0 + (a • (L x - L 0) + b • (L y - L 0))) : M →ₗ[R] N where
  toFun x := L x - L 0
  map_add' x y := by
    simpa only [one_smul, add_sub_cancel_left] using
      congrArg (· - L 0) (hL x y 1 1)
  map_smul' a x := by
    simpa only [zero_smul, add_zero, add_sub_cancel_left, RingHom.id_apply] using
      congrArg (· - L 0) (hL x 0 a 0)

theorem solve_affine [Module.FaithfullyFlat R B]
    {p : M →ₗ[R] M'} {q : N →ₗ[R] N'} (hp : IsBaseChange B p) (hq : IsBaseChange B q)
    (L : M → N) (L' : M' → N')
    (hL : ∀ x y : M, ∀ a b : R, L (a • x + b • y) =
      L 0 + (a • (L x - L 0) + b • (L y - L 0)))
    (hL' : ∀ x y : M', ∀ a b : B, L' (a • x + b • y) =
      L' 0 + (a • (L' x - L' 0) + b • (L' y - L' 0)))
    (h : ∀ x, L' (p x) = q (L x)) (x' : M') (hx' : L' x' = 0) : ∃ x, L x = 0 := by
  have h₀ : L' 0 = q (L 0) := by simpa only [map_zero] using h 0
  obtain ⟨x, hx⟩ := solve_linear hp hq (linearPart L hL) (linearPart L' hL')
    (fun x => by change L' (p x) - L' 0 = q (L x - L 0); rw [h, h₀, map_sub])
    (-L 0) x' (by change L' x' - L' 0 = _; rw [hx', h₀, zero_sub, map_neg])
  refine ⟨x, ?_⟩
  change L x - L 0 = -L 0 at hx
  exact sub_eq_iff_eq_add.mp hx |>.trans (neg_add_cancel _)

end Linear

/-- Scalar extension through a pushout, viewed over the two original coefficient rings. -/
theorem baseChange_pushout {R B A D M N : Type*}
    [CommRing R] [CommRing B] [CommRing A] [CommRing D]
    [Algebra R B] [Algebra R A] [Algebra R D] [Algebra B D] [Algebra A D]
    [IsScalarTower R A D] [IsScalarTower R B D] [Algebra.IsPushout R B A D]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module D N]
    [Module R M] [Module R N] [Module A N] [Module B N]
    [IsScalarTower R A M] [IsScalarTower A D N] [IsScalarTower R A N]
    [IsScalarTower B D N] [IsScalarTower R B N]
    {p : M →ₗ[A] N} (hp : IsBaseChange D p) : IsBaseChange B (p.restrictScalars R) := by
  refine IsBaseChange.of_equiv ((Algebra.IsPushout.cancelBaseChange R B A D M).symm.trans
    (hp.equiv.restrictScalars B)) fun x => ?_
  rw [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
    LinearEquiv.restrictScalars_apply, hp.equiv_tmul, map_one, one_smul]
  rfl

end Langlands.Ngo.Hitchin.ReductionLifting
