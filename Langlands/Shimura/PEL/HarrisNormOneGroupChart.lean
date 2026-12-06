import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer
import Langlands.Shimura.PEL.HarrisNormOnePairComparison

/-! # The real group and compact charts on the Harris multiplier-one component -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean.HarishChandraPair

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "B" => ℝ ⊗[ℚ] A
local notation "τ" => harrisArchimedeanInvolution n I d
local notation "U" => normOneUnitary σ
local notation "K₀" => harrisCompactFactor D C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "e" => C.realSimilitudesEquiv D.totallyRealBasis

private def normOneUnitaryKernelEquiv : U ≃* (KottwitzReal.multiplier σ).ker where
  toFun g := ⟨g.val.val, g.property⟩
  invFun g := ⟨⟨g.val, by
    change (KottwitzReal.multiplier σ g.val) ^ 2 = 1
    rw [show KottwitzReal.multiplier σ g.val = 1 from g.property, one_pow]⟩, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def normOneGroupChartEquiv : U ≃* HarrisUnitaryGroup n I d :=
  (normOneUnitaryKernelEquiv D).trans
    (((σ).baseChange ℝ).unitaryEquivKernel.symm.trans
      (AlgebraInvolution.unitaryEquiv ((σ).baseChange ℝ) τ (D.realMatrixEquiv C)
        (D.realMatrixEquiv_involution C)))

private local instance : Fintype I := Fintype.ofFinite I
private local instance : TopologicalSpace B := moduleTopology ℝ B
local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

/-- The multiplier-one subgroup of the real norm-one slice is the Harris unitary matrix group,
with its real group topology. -/
def harrisNormOneGroupChart : U ≃ₜ* HarrisUnitaryGroup n I d where
  toMulEquiv := normOneGroupChartEquiv D C
  continuous_toFun := by
    have hf : Continuous (D.realMatrixEquiv C) :=
      IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
    refine continuous_induced_rng.mpr ((hf.units_map (D.realMatrixEquiv C).toMonoidHom).comp ?_)
    change Continuous (fun g : U => (g.val.val.val).1)
    exact continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    have hb : Continuous (D.realMatrixEquiv C).symm :=
      (D.realMatrixEquiv C).symm.toLinearMap.continuous_of_finiteDimensional
    exact continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_induced_rng.mpr
      (((hb.units_map (D.realMatrixEquiv C).symm.toMonoidHom).comp continuous_subtype_val).prodMk
        continuous_const)))

/-- The inverse unitary group chart agrees with the inverse similitude chart on each
matrix point of multiplier one. -/
theorem harrisNormOneGroupChart_symm_val (g : HarrisUnitaryGroup n I d) :
    ((D.harrisNormOneGroupChart C).symm g).val.val = (e).symm ((τ).unitaryInclusion g) :=
  Subtype.ext (Prod.ext (Units.ext rfl) rfl)

/-- On the compact group the inverse matrix chart is the group map in the pair inclusion. -/
theorem harrisNormOneGroupChart_symm_compact (k : Kc) :
    ((D.harrisNormOneGroupChart C).symm k.val).val.val =
      ((KottwitzReal.harrisNormOnePairInclusion D C).groupHom k).val := by
  rw [harrisNormOneGroupChart_symm_val]
  rfl

/-- The compact group of the multiplier-one pair identifies with the compact factor of the
actual Harris centralizer. -/
def harrisNormOneCompactChart : Kc ≃* K₀ := by
  let f : Kc →* K₀ := ((D.archimedeanCentralizer C).subtype.comp
    (KottwitzReal.harrisNormOnePairInclusion D C).groupHom).codRestrict K₀ fun k => by
      refine ⟨((KottwitzReal.harrisNormOnePairInclusion D C).groupHom k).property, ?_⟩
      change KottwitzReal.multiplier σ ((KottwitzReal.harrisNormOnePairInclusion D C).groupHom k).val = 1
      rw [← D.harrisNormOneGroupChart_symm_compact C k]
      exact ((D.harrisNormOneGroupChart C).symm k.val).property
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro k l h
    apply Subtype.ext
    apply (D.harrisNormOneGroupChart C).symm.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [D.harrisNormOneGroupChart_symm_compact C, D.harrisNormOneGroupChart_symm_compact C]
    exact congrArg (fun k : K₀ => k.val) h
  · intro k
    let g : U := ⟨⟨k.val, by
      change (KottwitzReal.multiplier σ k.val) ^ 2 = 1
      rw [show KottwitzReal.multiplier σ k.val = 1 from k.property.2, one_pow]⟩, k.property.2⟩
    let x := D.harrisNormOneGroupChart C g
    have he : (e) k.val = (τ).unitaryInclusion x := by
      have hx := D.harrisNormOneGroupChart_symm_val C (D.harrisNormOneGroupChart C g)
      rw [(D.harrisNormOneGroupChart C).symm_apply_apply g] at hx
      exact (congrArg (e) hx).trans ((e).apply_symm_apply _)
    have hx : x ∈ Kc := by
      change (τ).unitaryInclusion x ∈ harrisKInfinity n I d
      rw [← he]
      exact (D.realSimilitudesEquiv_mem_harrisKInfinity C k.val).mpr k.property.1
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change ((KottwitzReal.harrisNormOnePairInclusion D C).groupHom ⟨x, hx⟩).val = k.val
    rw [← D.harrisNormOneGroupChart_symm_compact C]
    change ((D.harrisNormOneGroupChart C).symm (D.harrisNormOneGroupChart C g)).val.val = g.val.val
    rw [(D.harrisNormOneGroupChart C).symm_apply_apply]

@[simp]
theorem harrisNormOneCompactChart_val (k : Kc) :
    (D.harrisNormOneCompactChart C k).val = ((KottwitzReal.harrisNormOnePairInclusion D C).groupHom k).val :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData
