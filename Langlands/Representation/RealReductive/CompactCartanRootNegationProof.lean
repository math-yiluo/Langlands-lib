import Langlands.Representation.RealReductive.CompactCartanRootNegationStatement
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace RealReductiveGroup

private def complexLieRe : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp (Complex.reLm.rTensor R.lieAlgebra)

private def complexLieIm : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp (Complex.imLm.rTensor R.lieAlgebra)

@[simp] private theorem complexLieRe_tmul (a : ℂ) (X : R.lieAlgebra) :
    R.complexLieRe (a ⊗ₜ[ℝ] X) = a.re • X := rfl

@[simp] private theorem complexLieIm_tmul (a : ℂ) (X : R.lieAlgebra) :
    R.complexLieIm (a ⊗ₜ[ℝ] X) = a.im • X := rfl

private theorem complexLie_re_add_im (Y : R.complexLieAlgebra) :
    Y = (1 : ℂ) ⊗ₜ[ℝ] R.complexLieRe Y + Complex.I ⊗ₜ[ℝ] R.complexLieIm Y := by
  refine TensorProduct.inductionOn Y ?_ ?_
  · intro a X
    rw [complexLieRe_tmul, complexLieIm_tmul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul]
    congr 1
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im a).symm
  · intro Y Z hY hZ
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    rw [add_add_add_comm, ← hY, ← hZ]

private theorem complexLie_ext {Y Z : R.complexLieAlgebra}
    (hre : R.complexLieRe Y = R.complexLieRe Z) (him : R.complexLieIm Y = R.complexLieIm Z) :
    Y = Z := by
  calc
    Y = (1 : ℂ) ⊗ₜ[ℝ] R.complexLieRe Y + Complex.I ⊗ₜ[ℝ] R.complexLieIm Y :=
      R.complexLie_re_add_im Y
    _ = Z := by rw [hre, him, ← R.complexLie_re_add_im]

private theorem involutionTraceForm_lie_self (X Y : R.lieAlgebra)
    (hX : X ∈ R.realKAlgebra) :
    involutionTraceForm R.dagger ((⁅X, Y⁆ : R.lieAlgebra) : A) (Y : A) = 0 := by
  have h := (R.mem_realKAlgebra.mp hX)
  let B := involutionTraceForm R.dagger
  have he : B ((⁅X, Y⁆ : R.lieAlgebra) : A) (Y : A) =
      -B (Y : A) ((⁅X, Y⁆ : R.lieAlgebra) : A) := by
    change B ((X : A) * Y - (Y : A) * X) (Y : A) =
      -B (Y : A) ((X : A) * Y - (Y : A) * X)
    unfold B
    rw [map_sub, LinearMap.sub_apply,
      involutionTraceForm_mul_left R.dagger (X : A) (Y : A) (Y : A),
      involutionTraceForm_mul_right R.dagger (X : A) (Y : A) (Y : A), h]
    simp only [neg_mul, mul_neg, map_neg, map_sub]
    ring
  change B ((⁅X, Y⁆ : R.lieAlgebra) : A) (Y : A) = 0
  have hs := involutionTraceForm_comm R.dagger (Y : A) ((⁅X, Y⁆ : R.lieAlgebra) : A)
  change B (Y : A) ((⁅X, Y⁆ : R.lieAlgebra) : A) =
    B ((⁅X, Y⁆ : R.lieAlgebra) : A) (Y : A) at hs
  linarith

end RealReductiveGroup

/-- Split a root vector into real and imaginary parts and use skew-adjointness to
show that the eigenvalue is purely imaginary. Changing the sign of its imaginary
part then gives a nonzero vector for the opposite root. -/
theorem compactCartanRootNegation : CompactCartanRootNegationStatement R := by
  intro 𝔱 h𝔱 α hα
  obtain ⟨Y, hY, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  let U := R.complexLieRe Y
  let V := R.complexLieIm Y
  have hYeq : Y = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V := R.complexLie_re_add_im Y
  have h₀ : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! h
    apply hY₀
    rw [hYeq, h.1, h.2, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  rw [R.mem_rootSpace] at hY
  have hcoord (X : 𝔱) :
      ⁅(X : R.lieAlgebra), U⁆ = (α X).re • U - (α X).im • V ∧
      ⁅(X : R.lieAlgebra), V⁆ = (α X).im • U + (α X).re • V := by
    have h := hY X
    rw [hYeq, LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one] at h
    constructor
    · simpa [Complex.mul_re, sub_eq_add_neg, neg_smul] using congrArg (R.complexLieRe) h
    · simpa [Complex.mul_im] using congrArg (R.complexLieIm) h
  have himaginary (X : 𝔱) : (α X).re = 0 := by
    let B := involutionTraceForm R.dagger
    have hu := R.involutionTraceForm_lie_self X U (h𝔱.2 X.property)
    have hv := R.involutionTraceForm_lie_self X V (h𝔱.2 X.property)
    rw [(hcoord X).1] at hu
    rw [(hcoord X).2] at hv
    let ι := R.lieAlgebra.toSubmodule.subtype
    change B (ι ((α X).re • U - (α X).im • V)) (U : A) = 0 at hu
    change B (ι ((α X).im • U + (α X).re • V)) (V : A) = 0 at hv
    simp only [map_smul, LinearMap.smul_apply, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul] at hu hv
    change (α X).re * B (U : A) (U : A) - (α X).im * B (V : A) (U : A) = 0 at hu
    change (α X).im * B (U : A) (V : A) + (α X).re * B (V : A) (V : A) = 0 at hv
    have he : (α X).re * (B (U : A) (U : A) + B (V : A) (V : A)) = 0 := by
      have hsymm : B (V : A) (U : A) = B (U : A) (V : A) :=
        involutionTraceForm_comm R.dagger (V : A) (U : A)
      rw [hsymm] at hu
      exact (mul_add _ _ _).trans (by linarith)
    have hpos (W : R.lieAlgebra) (hW : W ≠ 0) : 0 < B (W : A) (W : A) :=
      involutionTraceForm_self_pos R.dagger_isPositive (by
        intro hz
        exact hW (Subtype.ext hz))
    have hnonneg (W : R.lieAlgebra) : 0 ≤ B (W : A) (W : A) := by
      by_cases hW : W = 0
      · simp [hW, B]
      · exact (hpos W hW).le
    have hn : 0 < B (U : A) (U : A) + B (V : A) (V : A) :=
      h₀.elim (fun h => add_pos_of_pos_of_nonneg (hpos U h) (hnonneg V))
        (fun h => add_pos_of_nonneg_of_pos (hnonneg U) (hpos V h))
    exact (mul_eq_zero.mp he).resolve_right hn.ne'
  refine ⟨himaginary, neg_ne_zero.mpr hα.1, ?_⟩
  let Z : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] (-V)
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨Z, (R.mem_rootSpace 𝔱).mpr ?_, ?_⟩
  · intro X
    apply R.complexLie_ext
    · simp [Z, LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul, smul_add,
        TensorProduct.smul_tmul', smul_eq_mul, Complex.mul_re, himaginary X, (hcoord X).1]
    · simp [Z, LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul, smul_add,
        TensorProduct.smul_tmul', smul_eq_mul, Complex.mul_im, himaginary X, (hcoord X).2]
  · intro hz
    have hu : U = 0 := by simpa [Z] using congrArg (R.complexLieRe) hz
    have hv : V = 0 := by simpa [Z] using congrArg (R.complexLieIm) hz
    exact h₀.elim (fun h => h hu) (fun h => h hv)

end Langlands.RealReductive
