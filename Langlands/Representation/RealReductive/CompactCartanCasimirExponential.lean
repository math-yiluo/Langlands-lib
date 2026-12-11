import Langlands.Representation.RealReductive.CompactCartanRadialCasimir

noncomputable section

open Langlands.Algebra.LieCasimir
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private complexCartanEquiv from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- The real trace form restricted to the Cartan subalgebra. -/
def realCartanTraceForm (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : LinearMap.BilinForm ℝ 𝔱 :=
  R.lieAlgebraTraceForm.comp 𝔱.incl.toLinearMap 𝔱.incl.toLinearMap

theorem realCartanTraceForm_nondegenerate (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    (R.realCartanTraceForm 𝔱).Nondegenerate := by
  have hleft (X : 𝔱) (hX : ∀ Y : 𝔱, R.realCartanTraceForm 𝔱 X Y = 0) : X = 0 :=
    Subtype.ext (R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 X.property fun Y hY =>
      hX ⟨Y, hY⟩)
  exact ⟨hleft, fun X hX => hleft X fun Y =>
    (R.lieAlgebraTraceForm_symmetric X.val Y.val).trans (hX Y)⟩

/-- The quadratic Cartan Casimir is the sum of products in a real basis and its trace dual,
embedded by complexification. -/
theorem compactCartanCasimir_eq_sum_realTraceDual (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {J : Type w} [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ 𝔱) :
    R.compactCartanCasimir h𝔱 =
      ∑ i, ι ((1 : ℂ) ⊗ₜ[ℝ] (b i).val) *
        ι ((1 : ℂ) ⊗ₜ[ℝ] ((R.realCartanTraceForm 𝔱).dualBasis
          (R.realCartanTraceForm_nondegenerate h𝔱) b i).val) := by
  let c := (b.baseChange ℂ).map (complexCartanEquiv R 𝔱).toLinearEquiv
  let d := (R.realCartanTraceForm 𝔱).dualBasis (R.realCartanTraceForm_nondegenerate h𝔱) b
  have hc (i : J) : c i = R.complexCartanOne (b i) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rfl
  have hdual : (R.complexCartanTraceForm 𝔱).dualBasis
      (R.complexCartanTraceForm_nondegenerate h𝔱) c =
      fun i => R.complexCartanOne (d i) := by
    apply (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).mpr
    intro i j
    rw [hc]
    change R.complexTraceForm (R.complexCartanOne (d i)).val
      (R.complexCartanOne (b j)).val = _
    rw [R.coe_complexCartanOne, R.coe_complexCartanOne, R.complexTraceForm_tmul, one_mul,
      Complex.real_smul, mul_one]
    change ((R.realCartanTraceForm 𝔱 (d i) (b j) : ℝ) : ℂ) = _
    rw [LinearMap.BilinForm.apply_dualBasis_left]
    split_ifs <;> norm_num
  rw [compactCartanCasimir, casimirImage_basis_independent _ _ _ c, casimirImage, hdual]
  simp only [LieHom.comp_apply, hc, LieSubalgebra.coe_incl, R.coe_complexCartanOne, d]

end Langlands.RealReductive.RealReductiveGroup
