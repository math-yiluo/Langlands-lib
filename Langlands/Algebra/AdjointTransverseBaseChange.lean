import Langlands.Algebra.AdjointCentralizerTransverseAction
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-! # Scalar extension of the transverse adjoint action -/

open Function LieAlgebra Module TensorProduct
open scoped TensorProduct

noncomputable section

namespace Langlands.Algebra

variable {K A L : Type*} [Field K] [Field A] [Algebra K A]
  [LieRing L] [LieAlgebra K L]

local notation "LC" => A ⊗[K] L
local notation "oneTensor" s => TensorProduct.tmul K (1 : A) s

private theorem ad_oneTensor (s : L) :
    ad A LC (oneTensor s) = (ad K L s).baseChange A :=
  LieModule.toEnd_baseChange K A L L s

/-- Scalar extension identifies the tensor product of the adjoint range
with the range of the scalar-extended adjoint endomorphism. -/
def adjointRangeBaseChangeEquiv (s : L) :
    A ⊗[K] (ad K L s).range ≃ₗ[A] (ad A LC (oneTensor s)).range := by
  let j := (ad K L s).range.subtype.baseChange A
  have hj : Injective j := Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hr : j.range = (ad A LC (oneTensor s)).range := by
    rw [ad_oneTensor]
    ext z
    exact SetLike.ext_iff.mp (LinearMap.lTensor_range (g := ad K L s) A).symm z
  exact (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hr)

@[simp]
theorem coe_adjointRangeBaseChangeEquiv_tmul (s : L) (a : A) (v : (ad K L s).range) :
    (adjointRangeBaseChangeEquiv (A := A) s (a ⊗ₜ[K] v) : LC) = a ⊗ₜ[K] (v : L) :=
  rfl

/-- The image of a centralizer element under extension of scalars. -/
def adjointCentralizerBaseChangePoint {s : L} (x : adjointCentralizer (K := K) s) :
    adjointCentralizer (K := A) (oneTensor s) :=
  ⟨oneTensor (x : L), by
    rw [mem_adjointCentralizer_iff, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      (mem_adjointCentralizer_iff s (x : L)).mp x.2, tmul_zero]⟩

theorem adjointCentralizerTransverseAction_baseChange {s : L}
    (x : adjointCentralizer (K := K) s) :
    let e := adjointRangeBaseChangeEquiv (A := A) s
    adjointCentralizerTransverseAction (oneTensor s) (adjointCentralizerBaseChangePoint x) =
      e.toLinearMap ∘ₗ (adjointCentralizerTransverseAction s x).baseChange A ∘ₗ e.symm.toLinearMap := by
  intro e
  let T := adjointCentralizerTransverseAction (oneTensor s) (adjointCentralizerBaseChangePoint x)
  let S := (adjointCentralizerTransverseAction s x).baseChange A
  have h : T.comp e.toLinearMap = e.toLinearMap.comp S := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, T, S,
        coe_adjointCentralizerTransverseAction_apply, coe_adjointRangeBaseChangeEquiv_tmul,
        LinearMap.baseChange_tmul]
      change ⁅oneTensor (x : L), a ⊗ₜ[K] (v : L)⁆ = a ⊗ₜ[K] ⁅(x : L), (v : L)⁆
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  apply LinearMap.ext
  intro v
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, T, S] using
    LinearMap.congr_fun h (e.symm v)

/-- The transverse determinant of a scalar-extended centralizer element is
the image of its original transverse determinant. -/
theorem det_adjointCentralizerTransverseAction_baseChange [FiniteDimensional K L]
    {s : L} (x : adjointCentralizer (K := K) s) :
    LinearMap.det (adjointCentralizerTransverseAction (oneTensor s)
      (adjointCentralizerBaseChangePoint x)) =
      algebraMap K A (LinearMap.det (adjointCentralizerTransverseAction s x)) := by
  rw [adjointCentralizerTransverseAction_baseChange, LinearMap.det_conj, LinearMap.det_baseChange]

end Langlands.Algebra
