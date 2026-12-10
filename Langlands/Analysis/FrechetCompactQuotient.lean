import Langlands.Analysis.FrechetCompactPerturbation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-! # Quotient finiteness from a compact lift -/

namespace Langlands.Analysis

variable {E A Z : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup Z]
  [Module ℂ E] [Module ℂ A] [Module ℂ Z] [Module ℝ E] [Module ℝ A] [Module ℝ Z]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ Z]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [FirstCountableTopology E] [CompleteSpace E]
  [UniformSpace A] [IsUniformAddGroup A] [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A]
  [FirstCountableTopology A] [CompleteSpace A]
  [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z]
  [FirstCountableTopology Z] [T2Space Z] [BaireSpace Z]

/-- A compact operator that is surjective modulo the range of a continuous linear map
forces that range to have finite codimension. -/
theorem finite_quotient_of_compact_map_surjective_mod_range
    (r : E →L[ℂ] Z) (d : A →L[ℂ] Z) (hr : IsCompactOperator r)
    (hs : Function.Surjective (d.toLinearMap.range.mkQ.comp r.toLinearMap)) :
    Module.Finite ℂ (Z ⧸ d.toLinearMap.range) := by
  let v : E × A →L[ℂ] Z := r.comp (ContinuousLinearMap.fst ℂ E A)
  let b : E × A →L[ℂ] Z := d.comp (ContinuousLinearMap.snd ℂ E A)
  let R := d.toLinearMap.range
  have hu : Function.Surjective (b.restrictScalars ℝ + v.restrictScalars ℝ) := by
    intro z
    obtain ⟨x, hx⟩ := hs (R.mkQ z)
    have hzero : R.mkQ (z - r x) = 0 := by
      change R.mkQ (r x) = R.mkQ z at hx
      rw [map_sub, hx, sub_self]
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero R).mp hzero
    change d a = z - r x at ha
    refine ⟨(x, a), ?_⟩
    change d a + r x = z
    rw [ha, sub_add_cancel]
  have hv : IsCompactOperator (v.restrictScalars ℝ) :=
    hr.comp_clm (ContinuousLinearMap.fst ℂ E A)
  have hb : (b.restrictScalars ℝ).toLinearMap.range = R.restrictScalars ℝ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(0, a), rfl⟩
  have h : FrechetCompactPerturbationStatement := frechetCompactPerturbation
  unfold FrechetCompactPerturbationStatement at h
  have hf := (h (E := E × A) (F := Z) (b.restrictScalars ℝ) (v.restrictScalars ℝ) hu hv).1
  rw [hb] at hf
  let : Module.Finite ℝ (Z ⧸ R) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℝ R)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (Z ⧸ R)

end Langlands.Analysis
