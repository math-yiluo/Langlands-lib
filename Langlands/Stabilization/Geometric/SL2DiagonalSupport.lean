import Langlands.Stabilization.Geometric.LocalHeightSlice
import Langlands.GroupScheme.SpecialLinearBinaryDiagonal
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.Matrix

/-! # Compact bounds on the split diagonal torus in SL₂ -/

noncomputable section
open Set MeasureTheory Topology ValuativeRel MulOpposite
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme.SpecialLinear.BinaryUpper
open scoped MatrixGroups Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Trace of the split diagonal with entries `t⁻¹, t`. -/
def diagonalTrace (t : Fˣ) : F := (t : F) + (↑t⁻¹ : F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem diagonalTrace_inv (t : Fˣ) : diagonalTrace t⁻¹ = diagonalTrace t := by
  simp only [diagonalTrace, inv_inv, add_comm]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A bounded trace bounds both diagonal entries. -/
private theorem diagonal_mem {K : Set F} {t : Fˣ} (ht : diagonalTrace t ∈ K) :
    (t : F) ∈ (𝒪[F] : Set F) ∪ (fun p : F × F => p.1 - p.2) '' (K ×ˢ (𝒪[F] : Set F)) := by
  rcases (valuation F).valuationSubring.mem_or_inv_mem (t : F) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(diagonalTrace t, ↑t⁻¹), ⟨ht, ?_⟩, add_sub_cancel_right _ _⟩
    change (↑t⁻¹ : F) ∈ (𝒪[F] : Set F)
    rw [Units.val_inv_eq_inv_val]
    exact h

/-- Properness of the map from Levi classes to ambient trace parameters, including
at the scalar parameters `±1`. -/
theorem isProperMap_diagonalTrace : IsProperMap (diagonalTrace (F := F)) := by
  have hc : Continuous (diagonalTrace (F := F)) :=
    Units.continuous_val.add (Units.continuous_val.comp continuous_inv)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  have ho : IsCompact (𝒪[F] : Set F) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace 𝒪[F]))
  have hB := ho.union ((hK.prod ho).image (continuous_fst.sub continuous_snd))
  have hP := hB.prod (hB.image opHomeomorph.continuous)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage hP).of_isClosed_subset
    (hK.isClosed.preimage hc) (fun t ht => ?_)
  exact ⟨diagonal_mem ht, _, diagonal_mem (t := t⁻¹) (by rw [diagonalTrace_inv]; exact ht), rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Trace of the actual determinant-one matrix whose last diagonal entry is `t`. -/
theorem trace_diagonalMatrix (t : Fˣ) : (diagonalMatrix t).val.trace = diagonalTrace t := by
  simp [diagonalMatrix, diagonalTrace, Matrix.trace_fin_two, add_comm]

theorem continuous_sl2Trace : Continuous (fun g : SL(2, F) => g.val.trace) := by
  simp only [Matrix.trace_fin_two]
  fun_prop

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem sl2Trace_conj (g x : SL(2, F)) : (g * x * g⁻¹).val.trace = x.val.trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- The diagonal elements with a conjugate in the support are contained in a compact
set of the torus. The same bound works after Weyl inversion. -/
theorem diagonalSupport (f : SL(2, F) → ℂ) (hf : HasCompactSupport f) :
    ∃ K : Set Fˣ, IsCompact K ∧ (∀ t, t ∈ K ↔ t⁻¹ ∈ K) ∧
      ∀ t (g : SL(2, F)), f (g⁻¹ * diagonalMatrix t * g) ≠ 0 → t ∈ K := by
  let T := fun x : SL(2, F) => x.val.trace
  refine ⟨diagonalTrace ⁻¹' (T '' tsupport f),
    isProperMap_diagonalTrace.isCompact_preimage (hf.image continuous_sl2Trace), ?_, ?_⟩
  · intro t
    simp only [mem_preimage, diagonalTrace_inv]
  · intro t g h
    refine ⟨_, subset_closure (show g⁻¹ * diagonalMatrix t * g ∈ Function.support f from h), ?_⟩
    simpa only [T, inv_inv, trace_diagonalMatrix] using sl2Trace_conj g⁻¹ (diagonalMatrix t)

/-- Uniformity over all the measures on the centralizer quotient and all weights,
including arbitrary scalar normalizations of the weighted orbital integral. -/
theorem diagonalWeightedSupport (f : SL(2, F) → ℂ) (hf : HasCompactSupport f) :
    ∃ K : Set Fˣ, IsCompact K ∧ (∀ t, t ∈ K ↔ t⁻¹ ∈ K) ∧
      ∀ (t : Fˣ) (μ : OrbitalLift.QuotientMeasure (diagonalMatrix t)) (c : ℂ)
        (w : LeftQuotient (twistedCentralizer (MonoidHom.id _) (diagonalMatrix t)) → ℂ),
        c * (∫ q, w q * twistedOrbitFunction (MonoidHom.id _) (diagonalMatrix t) f q ∂μ.ν) ≠ 0 →
          t ∈ K := by
  obtain ⟨K, hK, hi, hk⟩ := diagonalSupport f hf
  refine ⟨K, hK, hi, fun t μ c w hn => ?_⟩
  by_contra ht
  apply hn
  suffices h : ∀ q, twistedOrbitFunction (MonoidHom.id _) (diagonalMatrix t) f q = 0 by
    simp only [h, mul_zero, integral_zero]
  intro q
  refine Quotient.inductionOn q fun g => ?_
  exact not_ne_iff.mp (mt (hk t g) ht)

end Langlands.Stabilization.Geometric
