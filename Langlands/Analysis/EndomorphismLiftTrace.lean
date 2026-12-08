import Langlands.Analysis.OperatorTraceProof
import Mathlib.LinearAlgebra.Trace

/-! # The trace of a lifted finite endomorphism -/

noncomputable section

open ContinuousLinearMap

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

variable {U H : Type*} [AddCommGroup U] [Module ℂ U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Take the operator trace after lifting a finite endomorphism and multiplying
by the given bounded operator. -/
def liftedOperatorTrace
    (L : Module.End ℂ U →ₗ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H)
    (hTrace : ∀ F, IsTraceClass (A * L F)) : Module.End ℂ U →ₗ[ℂ] ℂ where
  toFun F := operatorTrace (A * L F)
  map_add' F G := by
    rw [map_add, mul_add, operatorTrace_add _ _ (hTrace F) (hTrace G)]
  map_smul' c F := by
    rw [map_smul, mul_smul_comm, operatorTrace_smul _ _ (hTrace F)]
    rfl

/-- The operator trace of the product is the finite trace times the trace for
a single lifted rank-one idempotent. -/
theorem operatorTrace_mul_endomorphismLift [Module.Finite ℂ U]
    (L : Module.End ℂ U →ₗ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H)
    (hL : ∀ F G, L (F * G) = L F * L G)
    (hA : ∀ F, Commute A (L F))
    (hTrace : ∀ F, IsTraceClass (A * L F))
    (q : U) (l : Module.Dual ℂ U) (hl : l q = 1) (F : Module.End ℂ U) :
    operatorTrace (A * L F) = LinearMap.trace ℂ U F * operatorTrace (A * L (l.smulRight q)) := by
  classical
  let τ := liftedOperatorTrace L A hTrace
  let E₀ : Module.End ℂ U := l.smulRight q
  have hRank (m : Module.Dual ℂ U) (v : U) : τ (m.smulRight v) = m v * τ E₀ := by
    let b := l.smulRight v
    let c := m.smulRight q
    have hbc : b * c = m.smulRight v := by
      ext x
      change l (m x • q) • v = m x • v
      rw [map_smul, hl, smul_eq_mul, mul_one]
    have hcb : c * b = (m v) • E₀ := by
      ext x
      change m (l x • v) • q = m v • (l x • q)
      rw [map_smul, smul_eq_mul, smul_smul, mul_comm (l x) (m v)]
    obtain ⟨-, -, hcyc⟩ :=
      operatorTraceCyclicity H H (A * L c) (L b) (ContinuousLinearMap.id ℂ H) (hTrace c)
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hcyc
    calc
      τ (m.smulRight v) = operatorTrace (A * L (b * c)) := by rw [hbc]; rfl
      _ = operatorTrace (L b * (A * L c)) := by rw [hL, ← mul_assoc, (hA b).eq, mul_assoc]
      _ = operatorTrace ((A * L c) * L b) := hcyc
      _ = τ (c * b) := by change _ = operatorTrace (A * L (c * b)); rw [hL, mul_assoc]
      _ = m v * τ E₀ := by rw [hcb, map_smul]; rfl
  let b := Module.finBasis ℂ U
  have hsum : (∑ i, (b.coord i).smulRight (F (b i))) = F := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul F,
      ← map_sum, Module.Basis.coord_apply, b.sum_repr]
  change τ F = LinearMap.trace ℂ U F * τ E₀
  rw [← hsum, map_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hRank, LinearMap.trace_smulRight]

/-- If the range of a trace-class operator is contained in an isometrically
embedded Hilbert space, its induced operator there has the same trace. -/
theorem operatorTrace_eq_of_isometric_range
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (j : E →ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (B : E →L[ℂ] E)
    (hA : IsTraceClass A) (hRange : ∀ x, A x ∈ LinearMap.range j.toLinearMap)
    (hAB : ∀ x, A (j x) = j (B x)) :
    IsTraceClass B ∧ operatorTrace A = operatorTrace B := by
  let C := j.toContinuousLinearMap
  let P := C.adjoint
  have hPC : P.comp C = ContinuousLinearMap.id ℂ E := j.adjoint_comp_self
  have hPC' (x : E) : P (C x) = x := congrArg (fun T : E →L[ℂ] E => T x) hPC
  have hPAB : (P.comp A).comp C = B := by
    apply ContinuousLinearMap.ext
    intro x
    change P (A (j x)) = B x
    rw [hAB]
    exact hPC' (B x)
  have hCA : (C.comp P).comp A = A := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hRange x
    change C y = A x at hy
    change C (P (A x)) = A x
    rw [← hy, hPC']
  obtain ⟨hB, -, ht⟩ := operatorTraceCyclicity H E A P C hA
  rw [hPAB] at hB ht
  obtain ⟨-, -, ht'⟩ := operatorTraceCyclicity H H A (C.comp P) (ContinuousLinearMap.id ℂ H) hA
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hCA] at ht'
  exact ⟨hB, ht'.trans ht.symm⟩

end Langlands.Analysis.OperatorIdeals
