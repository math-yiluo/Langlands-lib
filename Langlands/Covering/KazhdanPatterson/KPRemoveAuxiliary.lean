import Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair
import Langlands.Covering.KazhdanPatterson.KPTracePlaceDeterminant
import Langlands.Covering.KazhdanPatterson.KPTraceHeckeLimit

/-! # Removing auxiliary factors from a summable comparison -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTracePlace
open Finset

private theorem cancel_copies {ι : Type} (m : ι → ℕ) (f : ι → ℂ) {C L : ℂ} (hc : C ≠ 0)
    (hs : HasSum (fun i => C * ((m i : ℂ) * f i)) (C * L)) :
    HasSum (fun i : Σ j, Fin (m j) => f i.1) L := by
  apply kpTrace_hasSum_copies
  simpa only [inv_mul_cancel_left₀ hc] using hs.mul_left C⁻¹

variable {r n : ℕ} [NeZero n] {c : ℤ} {V A ι : Type} [Fintype V] [Fintype A]
  (P : V → KPTracePlace r n c) (Q : A → KPTracePlace r n c)

/-- A product identity with fixed tests at auxiliary places. The linear models
at the varying places may include independent unitary determinant twists. -/
def AuxiliaryComparison (y : ∀ u, (Q u).Test) (m : ∀ v, (P v).TwistedModel)
    (M : ι → ℕ) (b : ι → ∀ u, (Q u).Term) (a : ι → ∀ v, (P v).Term) : Prop :=
  ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
    HasSum (fun i => (M i : ℂ) * (∏ u, (Q u).cover (b i u) (y u)) * ∏ v, (P v).cover (a i v) (x v))
      ((∏ u, (Q u).linear (y u)) * ∏ v, (P v).twistedLinear (m v) (x v))

private theorem integral_factor (y : ∀ u, (Q u).Test) (hy : ∀ u, (Q u).IntegralPair (y u))
    (M : ι → ℕ) (b : ι → ∀ u, (Q u).Term) :
    (∏ u, (Q u).linear (y u)) ≠ 0 ∧
    ∃ k : ι → ℕ, ∀ i, (M i : ℂ) * (∏ u, (Q u).cover (b i u) (y u)) =
      (∏ u, (Q u).linear (y u)) * k i := by
  have h u := (hy u).2.2.2.2.2.2
  choose t ht using fun i u => (h u).2 (b i u)
  refine ⟨prod_ne_zero_iff.mpr fun u _ => (h u).1, fun i => M i * ∏ u, t i u, fun i => ?_⟩
  simp only [ht, prod_mul_distrib, Nat.cast_mul, Nat.cast_prod]
  ring

/-- Auxiliary traces with natural ratios may be absorbed into the spectral
index, even for an infinite summable comparison. -/
def RemoveAuxiliaryStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V A ι : Type} [Fintype V] [Fintype A]
    (P : V → KPTracePlace r n c) (Q : A → KPTracePlace r n c)
    (y : ∀ u, (Q u).Test), (∀ u, (Q u).IntegralPair (y u)) →
    ∀ (m : ∀ v, (P v).TwistedModel) (M : ι → ℕ) (b : ι → ∀ u, (Q u).Term)
      (a : ι → ∀ v, (P v).Term), AuxiliaryComparison P Q y m M b a →
    ∃ (S : Type) (d : S → ∀ v, (P v).Term), Comparison P d

theorem removeAuxiliary : RemoveAuxiliaryStatement := by
  intro r n _ c V A ι _ _ P Q y hy m M b a h
  obtain ⟨hc,k,hk⟩ := integral_factor Q y hy M b
  refine ⟨Σ j, Fin (k j), ?_⟩
  apply untwistComparison P m (fun i : Σ j, Fin (k j) => a i.1)
  intro x hx
  have hh := h x hx
  simp_rw [hk, mul_assoc] at hh
  exact cancel_copies k (fun i => ∏ v, (P v).cover (a i v) (x v)) hc hh

#check RemoveAuxiliaryStatement
end Langlands.KazhdanPatterson.KPTracePlace
