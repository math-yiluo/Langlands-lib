import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixRoots
import Langlands.BaseChange.Unitary.SimilitudeScalarValuation
import Langlands.BaseChange.Unitary.SimilitudeSplitLinear
import Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension

/-! # Residue degrees of the coefficient fields of a similitude group

See `PrincipalSeriesResidueDegrees.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped WithZero

namespace Langlands.BaseChange.Unitary

section Residue

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {B : Type*} [Field B] [TopologicalSpace B] [ValuativeRel B]
    [IsNonarchimedeanLocalField B]

private theorem exists_residue_power (φ : F →+* B) (hφ : Continuous φ) :
    ∃ d : ℕ, (LocalFieldData.ofInstances B).residueCardinality =
      (LocalFieldData.ofInstances F).residueCardinality ^ d := by
  let _ := φ.toAlgebra
  have h : Continuous (algebraMap F B) := hφ
  let _ := LocalField.valuativeExtension_of_continuous h
  exact ⟨_, localResidue_card F B⟩

private theorem residue_le_of_continuous (φ : F →+* B) (hφ : Continuous φ) :
    (LocalFieldData.ofInstances F).residueCardinality ≤
      (LocalFieldData.ofInstances B).residueCardinality := by
  obtain ⟨d, hd⟩ := exists_residue_power φ hφ
  have hp := (LocalFieldData.ofInstances B).residueCardinality_gt_one
  rw [hd] at hp ⊢
  have hd' : d ≠ 0 := by
    rintro rfl
    simp at hp
  exact Nat.le_self_pow hd' _

/-- The order-one element in the fixed field forces relative ramification index one,
so the residue extension has degree two. -/
theorem residueCardinality_fixedField_sq (c : B ≃+* B) (hc : Continuous c)
    (hu : IsUnramifiedQuadratic (LocalFieldData.ofInstances B) c) :
    (LocalFieldData.ofInstances B).residueCardinality =
      (fixedFieldLocalData c hc hu.2).residueCardinality ^ 2 := by
  let K := fixedField c
  let T := fixedFieldLocalData c hc hu.2
  let _ : TopologicalSpace K := T.topology
  let _ : ValuativeRel K := T.valuativeRel
  let _ : IsNonarchimedeanLocalField K := T.localField
  have hvK (a : K) : (LocalFieldData.ofInstances K).discreteValuation a =
      (LocalFieldData.ofInstances B).discreteValuation (a : B) :=
    congrArg (fun w : Valuation K ℤᵐ⁰ => w a) (fixedFieldLocalData_discreteValuation c hc hu.2)
  have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ hu.1
  have hcont : Continuous (algebraMap K B) := (fixedFieldLocalData_isEmbedding c hc hu.2).continuous
  let _ := LocalField.valuativeExtension_of_continuous hcont
  have he : localRamificationFactor K B = 1 := by
    have h1 : normalizedUnitOrder B (.ofMul (Units.map (algebraMap K B) (localUniformizer K))) =
        normalizedUnitOrder K (.ofMul (localUniformizer K)) := by
      change -WithZero.log ((LocalFieldData.ofInstances B).discreteValuation
        ((localUniformizer K : K) : B)) =
          -WithZero.log ((LocalFieldData.ofInstances K).discreteValuation (localUniformizer K : K))
      rw [hvK]
    unfold localRamificationFactor
    rw [h1, normalizedUnitOrder_localUniformizer]
    rfl
  have hd := localRamificationFactor_mul_residueDegree K B hcont
  rw [he, one_mul, hu.1] at hd
  exact (localResidue_card K B).trans (congrArg (fun r : ℕ => T.residueCardinality ^ r) hd)

end Residue

namespace SimilitudeModel

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) (φ : F →+* S) (hφ : Continuous φ)

/-- The coefficient-field residue degrees relative to any continuously embedded base field. -/
def entryDegreesOfScalar : C.EntryDegrees (LocalFieldData.ofInstances F).residueCardinality := by
  let g (w : C.unitary.W) := (Pi.evalRingHom _ w).comp (C.scalar.comp φ)
  have hg (w) : Continuous (g w) :=
    (continuous_apply w).comp (C.scalar_closedEmbedding.continuous.comp hφ)
  have hd (w) : ∃ d : ℕ, (C.unitary.localData w).residueCardinality =
      (LocalFieldData.ofInstances F).residueCardinality ^ d := exists_residue_power (g w) (hg w)
  choose d hd using hd
  have hi := Nat.pow_right_injective (LocalFieldData.ofInstances F).residueCardinality_gt_one
  refine ⟨d, hd, ?_, ?_⟩
  · intro w
    apply hi
    dsimp only
    rw [← hd, ← hd]
    exact le_antisymm (residue_le_of_continuous (C.unitary.c w).toRingHom
      (C.unitary.continuous_c w)) (residue_le_of_continuous (C.unitary.c w).symm.toRingHom
        (C.unitary.continuous_c_symm w))
  · intro w hw
    let c := C.unitary.fixedConj w hw
    have hc : Continuous c := C.unitary.continuous_fixedConj w hw
    have hu : IsUnramifiedQuadratic (LocalFieldData.ofInstances (C.unitary.B w)) c :=
      C.unitary.unramified w hw
    let K := fixedField c
    let T := fixedFieldLocalData c hc hu.2
    let _ : TopologicalSpace K := T.topology
    let _ : ValuativeRel K := T.valuativeRel
    let _ : IsNonarchimedeanLocalField K := T.localField
    let f : F →+* K := (g w).codRestrict K (fun x => C.fixedConj_scalar w hw (φ x))
    have hf : Continuous f := (fixedFieldLocalData_isEmbedding c hc hu.2).continuous_iff.mpr (hg w)
    obtain ⟨k, hk⟩ := exists_residue_power f hf
    refine ⟨k, hi ?_⟩
    dsimp only
    rw [← hd, pow_add, ← hk, ← pow_two]
    exact residueCardinality_fixedField_sq c hc hu

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Degrees of the base coefficient fields with respect to the base residue cardinality. -/
def baseEntryDegrees : D.base.EntryDegrees (LocalFieldData.ofInstances F).residueCardinality :=
  D.base.entryDegreesOfScalar (RingHom.id F) continuous_id

/-- Degrees after scalar extension, still with respect to the base residue cardinality. -/
def upperEntryDegrees : D.upper.EntryDegrees (LocalFieldData.ofInstances F).residueCardinality :=
  D.upper.entryDegreesOfScalar (algebraMap F D.extension.L) D.extension.continuous_algebraMap

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
