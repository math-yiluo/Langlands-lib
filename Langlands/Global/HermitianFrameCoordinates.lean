import Langlands.Global.HermitianFrameLattice

/-! # Rational polar duality and coordinates for Hermitian triples -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Algebra Module
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section Polar
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)

theorem frameTracePolar_swap (x y : V) : frameTracePolar σ a x y = frameTracePolar σ a y x := by
  rw [frameTracePolar, add_comm, frameTracePolar]

theorem frameTracePolar_smul (x y : V) (c : R) :
    frameTracePolar σ a x (c • y) = c * frameTracePolar σ a x y := by
  have he : c • y = (c • y.1, c • y.2.1, c • y.2.2) := rfl
  rw [he]
  simp only [frameTracePolar, framePair, σ.apply_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_add, map_smul, smul_eq_mul]

/-- The polar trace pairing as a map to the linear dual. -/
def framePolarMap : V →ₗ[R] Dual R V where
  toFun x := {
    toFun := frameTracePolar σ a x
    map_add' := frameTracePolar_add_right σ a x
    map_smul' := fun c y => frameTracePolar_smul σ a x y c }
  map_add' x y := LinearMap.ext fun z => frameTracePolar_add_left σ a x y z
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change frameTracePolar σ a (c • x) y = c * frameTracePolar σ a x y
    rw [frameTracePolar_swap, frameTracePolar_smul, frameTracePolar_swap σ a y x]

end Polar

variable {B : Type} [Ring B] [Algebra ℚ B] {ι : Type} [Fintype ι]
local notation "V" => (B × B × B)
variable (b : Basis ι ℚ (B × B × B)) (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)

section Extension
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)
local notation "W" => (D × D × D)

/-- Distribute scalar extension over the three coordinates. -/
def frameTensorEquiv : (R ⊗[ℚ] V) ≃ₗ[R] W :=
  (TensorProduct.prodRight ℚ R R B (B × B)).trans
    ((LinearEquiv.refl R D).prodCongr (TensorProduct.prodRight ℚ R R B B))

/-- The basis of extended triples obtained from a rational basis. -/
def extendedFrameBasis : Basis ι R W := (b.baseChange R).map (frameTensorEquiv R)

omit [Fintype ι] in
theorem extendedFrameBasis_apply (i : ι) : extendedFrameBasis b R i = frameExtension R (b i) := by
  rw [extendedFrameBasis, Basis.map_apply, Basis.baseChange_apply]
  rfl

theorem extendedFrameBasis_rational (x : V) (i : ι) :
    (extendedFrameBasis b R).equivFun (frameExtension R x) i = algebraMap ℚ R (b.equivFun x i) := by
  have hx : frameExtension R x = frameTensorEquiv R ((1 : R) ⊗ₜ[ℚ] x) := rfl
  rw [hx, extendedFrameBasis, Basis.equivFun_apply, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,
    Basis.equivFun_apply, Basis.baseChange_repr_tmul, _root_.Algebra.smul_def, mul_one]

variable [Module.Finite ℚ B]

theorem frameTracePolar_coordinates (y : V) (x : W) :
    frameTracePolar (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) x (frameExtension R y) =
      ∑ i, (extendedFrameBasis b R).equivFun x i *
        algebraMap ℚ R (frameTracePolar σ (a : B) y (b i)) := by
  rw [frameTracePolar_swap]
  let p := framePolarMap (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (frameExtension R y)
  change p x = _
  conv_lhs => rw [← (extendedFrameBasis b R).sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, extendedFrameBasis_apply, Basis.equivFun_apply, smul_eq_mul]
  exact congrArg (_ * ·) (frameTracePolar_extension σ a R y (b i))

end Extension

variable [Module.Finite ℚ B] [IsSimpleRing B] (ha : IsUnit (a : B))

/-- The symmetric unit coefficient gives a rational identification with the dual. -/
def framePolarEquiv : V ≃ₗ[ℚ] Dual ℚ V :=
  LinearEquiv.ofInjectiveOfFinrankEq (framePolarMap σ (a : B)) (by
    intro x y he
    apply sub_eq_zero.mp
    apply frameTracePolar_separating σ a (sub_eq_zero.mp a.property) ha
    intro z
    have hz : framePolarMap σ (a : B) (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact DFunLike.congr_fun hz z) Subspace.dual_finrank_eq.symm

variable [DecidableEq ι]

/-- Coordinates of rational frequencies in the trace dual of the given basis. -/
def frameDualCoordinates : V ≃ₗ[ℚ] (ι → ℚ) :=
  (framePolarEquiv σ a ha).trans b.dualBasis.equivFun

theorem frameDualCoordinates_apply (y : V) (i : ι) :
    frameDualCoordinates b σ a ha y i = frameTracePolar σ (a : B) y (b i) := by
  rw [frameDualCoordinates, LinearEquiv.trans_apply, Basis.equivFun_apply, Basis.dualBasis_repr]
  rfl

end Langlands.Global.WeilSiegel
