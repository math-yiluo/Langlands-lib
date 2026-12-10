import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # The roots of an elliptic Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- In an elliptic Cartan the split directions are exactly the split centre. -/
private theorem add_daggerLie_mem_lieSplitComponent (hh : R.IsEllipticCartan 𝔥)
    {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) :
    Y + R.daggerLie Y ∈ R.lieSplitComponent := by
  rw [← inf_pSpace_eq_lieSplitComponent hh]
  refine ⟨𝔥.add_mem hY (daggerLie_mem_of_isThetaStableCartan hh.1 Y hY), R.mem_pSpace.mpr ?_⟩
  simp only [AddMemClass.coe_add, coe_daggerLie, R.dagger.apply_add, R.dagger.apply_apply, add_comm]

/-- Every root of an elliptic Cartan is imaginary. -/
theorem isImaginaryCartanRoot_of_isEllipticCartan (hh : R.IsEllipticCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) : R.IsImaginaryCartanRoot 𝔥 α := by
  obtain ⟨X, hX, hX₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  let hd := daggerLie_mem_of_isThetaStableCartan hh.1
  have hsum := add_eq_zero_of_complexTraceForm_ne_zero hX (complexDagger_mem_cartanRootSpace hd hX)
    (R.complexTraceForm_complexDagger_ne_zero hX₀)
  refine ⟨hα, fun Y => ?_⟩
  let Z : 𝔥 := ⟨R.daggerLie Y, hd Y Y.2⟩
  have hS : ((Y + Z : 𝔥) : R.lieAlgebra) ∈ R.lieSplitComponent :=
    add_daggerLie_mem_lieSplitComponent hh Y.2
  have hbracket (U : R.complexLieAlgebra) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ((Y + Z : 𝔥) : R.lieAlgebra), U⁆ = 0 :=
    R.lie_tmul_eq_zero_of_mem_lieSplitComponent hS 1 U
  have hzero : α (Y + Z) = 0 :=
    (smul_eq_zero.mp (((R.mem_cartanRootSpace 𝔥).1 hX (Y + Z)).symm.trans (hbracket X))).resolve_right hX₀
  have hvalue : α Y + -(starRingEnd ℂ (α Z)) = 0 := DFunLike.congr_fun hsum Y
  have hplus := congrArg Complex.re hzero
  have hminus := congrArg Complex.re hvalue
  simp only [map_add, Complex.add_re, Complex.zero_re] at hplus
  simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.zero_re] at hminus
  linarith

/-- The root set of an elliptic Cartan identifies with its imaginary root set by
the identity on root functionals. -/
def ellipticCartanRootsEquivImaginaryRoots (hh : R.IsEllipticCartan 𝔥) :
    {α // R.IsCartanRoot 𝔥 α} ≃ {α // R.IsImaginaryCartanRoot 𝔥 α} where
  toFun α := ⟨α, isImaginaryCartanRoot_of_isEllipticCartan hh α.2⟩
  invFun α := ⟨α, α.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- On an elliptic Cartan the imaginary signature counts every root in the
second positive system that is absent from the first set. -/
theorem imaginarySignature_eq_of_isEllipticCartan (hh : R.IsEllipticCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP' : R.IsCartanPositiveSystem 𝔥 P') :
    R.imaginarySignature 𝔥 P P' = (-1 : ℂ) ^ (P' \ P).card := by
  unfold imaginarySignature
  have hfilter : ((P' \ P).filter (R.IsImaginaryCartanRoot 𝔥)) = P' \ P :=
    Finset.filter_true_of_mem fun α hα =>
      isImaginaryCartanRoot_of_isEllipticCartan hh (hP'.isCartanRoot (Finset.mem_sdiff.1 hα).1)
  rw [hfilter]

end Langlands.RealReductive.RealReductiveGroup
