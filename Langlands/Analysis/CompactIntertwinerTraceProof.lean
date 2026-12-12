import Langlands.Analysis.CompactIntertwinerTraceStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Proof of the compact intertwiner trace formula -/

noncomputable section

open Matrix MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace (operatorTrace_eq_linearMap_trace)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Analysis

universe u v

theorem compactIntertwinerTrace : CompactIntertwinerTraceStatement.{u, v} := by
  intro K _ _ _ _ _ _ _ μ _ _ H _ _ _ σ hσ d τ hτ _ B S C hC
  classical
  let W := intertwinersOf σ d τ
  let b := Pi.basisFun ℂ (Fin d)
  let y (i : Fin d) := S *ᵥ b i
  let w (i : Fin d) := matrixCoeffWeight τ hτ i (y i)
  let A (i : Fin d) : H →ₗ[ℂ] W :=
    { toFun := averageIntertwiner μ hσ τ hτ i
      map_add' := fun x z => by
        apply Subtype.ext
        ext a
        simp only [Submodule.coe_add]
        exact compactAverage_add hσ _ x z
      map_smul' := fun c x => by
        apply Subtype.ext
        ext a
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact compactAverage_smul hσ _ c x }
  let ev (i : Fin d) : W →ₗ[ℂ] H := (LinearMap.applyₗ (y i)).comp W.subtype
  let U : Submodule ℂ H := ⨆ i : Fin d, LinearMap.range (ev i)
  let (i : Fin d) : FiniteDimensional ℂ (LinearMap.range (ev i)) :=
    Module.Finite.range (ev i)
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup _
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let L (i : Fin d) : W →ₗ[ℂ] U :=
    (ev i).codRestrict U fun f => le_iSup (fun j => LinearMap.range (ev j)) i ⟨f, rfl⟩
  let T : H →L[ℂ] H := ∑ i, (compactAverageCLM μ hσ (w i)).comp B
  have hT (x : H) : T x = ∑ i, ev i (A i (B x)) := by
    rw [_root_.sum_apply]
    rfl
  have hmem (x : H) : T x ∈ U := by
    rw [hT]
    apply Submodule.sum_mem
    intro i _
    exact (L i (A i (B x))).property
  let T₀ : H →L[ℂ] U := T.codRestrict U hmem
  have hfac : U.subtypeL.comp T₀ = T := by ext x; rfl
  have htr := operatorTrace_finite_compression U.subtypeL T₀
  rw [hfac, operatorTrace_eq_linearMap_trace (T₀.comp U.subtypeL)] at htr
  let P (i : Fin d) : U →ₗ[ℂ] W := (A i).comp (B.toLinearMap.comp U.subtype)
  have hcompression : (T₀.comp U.subtypeL).toLinearMap = ∑ i, (L i).comp (P i) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    exact hT x
  have hreverse : ∑ i, (P i).comp (L i) = C := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    have hsum := HasWeakIntegral.finset_sum (μ := μ) Finset.univ fun i (_ : i ∈ Finset.univ) =>
      hasWeakIntegral_compactAverage hσ (matrixCoeffWeight τ hτ i a) (B (f.val (y i)))
    have hfixed (k : K) :
        (∑ i : Fin d, (τ k⁻¹ *ᵥ a) i • σ k (B (f.val (y i)))) = (C f).val a := by
      have hrepr : ∑ i, (τ k⁻¹ *ᵥ a) i • b i = τ k⁻¹ *ᵥ a := by
        simpa only [Pi.basisFun_repr, b] using b.sum_repr (τ k⁻¹ *ᵥ a)
      calc
        _ = ∑ i : Fin d, (τ k⁻¹ *ᵥ a) i • σ k ((C f).val (b i)) := by
          simp only [hC, y]
        _ = σ k ((C f).val (τ k⁻¹ *ᵥ a)) := by
          conv_rhs => rw [← hrepr]
          simp only [map_sum, map_smul]
        _ = (C f).val a := by
          rw [← (C f).property k, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
            Matrix.one_mulVec]
    have h := hsum.congr_ae (Filter.Eventually.of_forall fun k => by simpa using hfixed k)
    rw [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.sum_apply]
    exact h.unique (hasWeakIntegral_const (μ := μ) ((C f).val a))
  refine ⟨T, htr.1, ?_, ?_⟩
  · rw [htr.2, hcompression, map_sum, ← hreverse, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' (P i) (L i)
  · intro x
    have hchar (k : K) : ∑ i : Fin d, w i k = Matrix.trace (τ k⁻¹ * S) := by
      simp only [w, matrixCoeffWeight_apply, y, b, Pi.basisFun_apply,
        Matrix.mulVec_single_one, ← Matrix.col_mul_eq_mulVec_col, Matrix.trace, Matrix.diag_apply]
      rfl
    have hc : Continuous fun k : K => Matrix.trace (τ k⁻¹ * S) := by
      simpa only [hchar] using continuous_finsetSum Finset.univ fun i _ => (w i).continuous
    have hi := (hc.smul (continuous_orbit hσ (B x))).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    refine ⟨hi, ?_⟩
    have hsum := HasWeakIntegral.finset_sum (μ := μ) Finset.univ fun i (_ : i ∈ Finset.univ) =>
      hasWeakIntegral_compactAverage hσ (w i) (B x)
    have h :
        HasWeakIntegral μ (fun k : K => Matrix.trace (τ k⁻¹ * S) • σ k (B x))
          (∑ i, compactAverage μ σ (w i) (B x)) :=
      hsum.congr_ae (Filter.Eventually.of_forall fun k => by
        change (∑ i : Fin d, w i k • σ k (B x)) = Matrix.trace (τ k⁻¹ * S) • σ k (B x)
        rw [← Finset.sum_smul, hchar])
    rw [hT]
    apply h.unique
    intro ℓ
    exact ⟨ℓ.integrable_comp hi, (ℓ.integral_comp_comm hi).symm⟩

end Langlands.Analysis
