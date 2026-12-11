import Langlands.Representation.RealReductive.ComplexTraceCasimir
import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private mem_complexCartanSubalgebra_of_zeroRoot from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private eq_zero_of_mem_zeroRootSpace_trace_orthogonal from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The zero root space is the complexified Cartan. -/
theorem cartanRootSpace_zero_eq_complexCartan (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    R.cartanRootSpace 𝔱 0 = (H).toSubmodule := by
  ext Z
  constructor
  · exact mem_complexCartanSubalgebra_of_zeroRoot R h𝔱
  · intro hZ
    let := R.isLieAbelian_complexCartan h𝔱
    refine (R.mem_cartanRootSpace 𝔱).mpr fun Y => ?_
    rw [LinearMap.zero_apply, zero_smul, ← R.coe_complexCartanOne Y]
    exact congrArg Subtype.val (trivial_lie_zero H H (R.complexCartanOne Y) ⟨Z, hZ⟩)

/-- The complex trace form restricted to the complexified Cartan. -/
def complexCartanTraceForm (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    LinearMap.BilinForm ℂ (R.complexCartanSubalgebra 𝔱) :=
  R.complexTraceForm.comp (R.complexCartanSubalgebra 𝔱).incl.toLinearMap
    (R.complexCartanSubalgebra 𝔱).incl.toLinearMap

/-- The restriction of the trace form to a complexified Cartan is nondegenerate. -/
theorem complexCartanTraceForm_nondegenerate (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    (R.complexCartanTraceForm 𝔱).Nondegenerate := by
  have hleft (Z : H) (hZ : ∀ Y : H, R.complexCartanTraceForm 𝔱 Z Y = 0) : Z = 0 := by
    apply Subtype.ext
    apply eq_zero_of_mem_zeroRootSpace_trace_orthogonal R h𝔱
    · rw [R.cartanRootSpace_zero_eq_complexCartan h𝔱]
      exact Z.property
    · intro Y
      exact hZ (R.complexCartanOne Y)
  exact ⟨hleft, fun Z hZ => hleft Z fun Y =>
    (R.complexTraceForm_comm Z.val Y.val).trans (hZ Y)⟩

/-- The vector representing a complex Cartan form under the trace pairing. -/
def complexCartanTraceDual (h𝔱 : R.IsCartanSubalgebra 𝔱) : Module.Dual ℂ H ≃ₗ[ℂ] H :=
  ((R.complexCartanTraceForm 𝔱).toDual (R.complexCartanTraceForm_nondegenerate h𝔱)).symm

theorem complexTraceForm_complexCartanTraceDual (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (ν : Module.Dual ℂ H) (Y : H) :
    R.complexTraceForm (R.complexCartanTraceDual h𝔱 ν : R.complexLieAlgebra) Y = ν Y := by
  exact LinearMap.congr_fun
    (((R.complexCartanTraceForm 𝔱).toDual
      (R.complexCartanTraceForm_nondegenerate h𝔱)).apply_symm_apply ν) Y

/-- For an imaginary form, the complex trace dual is the real coroot multiplied by `−i`. -/
theorem complexCartanTraceDual_complexCartanForm (h𝔱 : R.IsCompactCartan 𝔱)
    (α : 𝔱 →ₗ[ℝ] ℂ) (hα : ∀ X, (α X).re = 0) :
    R.complexCartanTraceDual h𝔱.1 (R.complexCartanForm α) =
      -Complex.I • R.complexCartanOne (R.corootVector 𝔱 α) := by
  apply (R.complexCartanTraceDual h𝔱.1).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  apply R.complexCartan_ext
  intro Y
  have hY : -R.lieAlgebraTraceForm (R.corootVector 𝔱 α) Y = (α Y).im := by
    rw [R.lieAlgebraTraceForm_apply]
    exact R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱.2 α) Y
  change R.complexTraceForm (-Complex.I • (R.complexCartanOne (R.corootVector 𝔱 α)).val)
    (R.complexCartanOne Y).val = R.complexCartanForm α (R.complexCartanOne Y)
  rw [R.coe_complexCartanOne, R.coe_complexCartanOne, map_smul,
    LinearMap.smul_apply, R.complexTraceForm_tmul, one_mul, Complex.real_smul, mul_one,
    R.complexCartanForm_one]
  apply Complex.ext
  · simp [Complex.mul_re, hα Y]
  · simpa [Complex.mul_im] using hY

/-- Opposite root vectors paired to one have bracket equal to the trace dual of the root. -/
theorem bracket_eq_complexCartanTraceDual (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} {X Y : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace 𝔱 α) (hY : Y ∈ R.cartanRootSpace 𝔱 (-α))
    (hXY : R.complexTraceForm X Y = 1) :
    ⁅X, Y⁆ = (R.complexCartanTraceDual h𝔱 (R.complexCartanForm α) : R.complexLieAlgebra) := by
  let Z := R.complexCartanTraceDual h𝔱 (R.complexCartanForm α)
  have hbr : ⁅X, Y⁆ ∈ R.cartanRootSpace 𝔱 0 := by
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hX hY
  have hZ : (Z : R.complexLieAlgebra) ∈ R.cartanRootSpace 𝔱 0 := by
    rw [R.cartanRootSpace_zero_eq_complexCartan h𝔱]
    exact Z.property
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_zeroRootSpace_trace_orthogonal R h𝔱
    ((R.cartanRootSpace 𝔱 0).sub_mem hbr hZ)
  intro V
  have hbrV : R.complexTraceForm ⁅X, Y⁆ ((1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra)) = α V := by
    rw [R.complexTraceForm_comm, ← R.complexTraceForm_invariant,
      (R.mem_cartanRootSpace 𝔱).mp hX V, map_smul, LinearMap.smul_apply, hXY,
      smul_eq_mul, mul_one]
  have hZV := R.complexTraceForm_complexCartanTraceDual h𝔱 (R.complexCartanForm α)
    (R.complexCartanOne V)
  rw [R.coe_complexCartanOne, R.complexCartanForm_one] at hZV
  rw [map_sub, LinearMap.sub_apply, hbrV, hZV, sub_self]

end Langlands.RealReductive.RealReductiveGroup
