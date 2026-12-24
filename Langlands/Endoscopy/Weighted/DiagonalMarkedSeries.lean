import Langlands.Endoscopy.Weighted.DiagonalUniformizer
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Rational expansions on the quotient at the marked places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField PowerSeries

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

theorem marked_coeff_mem_range (a : P.deckFixed s) (i : ℕ) :
    coeff i ((P.markedPoint s).baseSeries a) ∈ Set.range (algebraMap k K) := by
  apply mem_range_of_arithmetic_fixed
  change arithmetic k K ((P.markedPoint s).atOrder i a.val) =
    (P.markedPoint s).atOrder i a.val
  rw [P.frobenius_atOrder, a.property]

private theorem exists_markedSeries :
    ∃ e : P.deckFixed s →ₐ[k] PowerSeries k,
      ∀ a, PowerSeries.map (algebraMap k K) (e a) = (P.markedPoint s).baseSeries a := by
  let j := PowerSeries.mapAlgHom (Algebra.ofId k K)
  have hj : Function.Injective j := PowerSeries.map_injective _ (algebraMap k K).injective
  have hr : ∀ a, (P.markedPoint s).baseSeries a ∈ j.range := by
    intro a
    choose c hc using P.marked_coeff_mem_range s a
    refine ⟨PowerSeries.mk c, ?_⟩
    change PowerSeries.map (algebraMap k K) (PowerSeries.mk c) = _
    ext i
    rw [coeff_map, coeff_mk, hc]
  let e := AlgEquiv.ofInjective j hj
  let b := (P.markedPoint s).baseSeries.codRestrict j.range hr
  exact ⟨e.symm.toAlgHom.comp b, fun a => congrArg Subtype.val (e.apply_symm_apply (b a))⟩

/-- Expansion in the base field parameter at a marked place of the quotient. -/
def markedSeries : P.deckFixed s →ₐ[k] PowerSeries k := (P.exists_markedSeries s).choose

theorem map_markedSeries (a : P.deckFixed s) :
    PowerSeries.map (algebraMap k K) (P.markedSeries s a) = (P.markedPoint s).series a.val :=
  (P.exists_markedSeries s).choose_spec a

theorem markedSeries_injective : Function.Injective (P.markedSeries s) := by
  intro a b h
  apply (P.markedPoint s).baseSeries_injective
  rw [FibrePoint.baseSeries_apply, FibrePoint.baseSeries_apply, ← P.map_markedSeries,
    ← P.map_markedSeries, h]

@[simp] theorem markedSeries_parameter : P.markedSeries s (P.fixedParameter s) = X := by
  apply PowerSeries.map_injective _ (algebraMap k K).injective
  rw [P.map_markedSeries, PowerSeries.map_X]
  exact (P.markedPoint s).baseSeries_parameter

theorem markedSeries_dvd_iff (a : P.deckFixed s) (m : ℕ) :
    X ^ m ∣ P.markedSeries s a ↔ a ∈ (P.markedPoint s).basePlace ^ m := by
  rw [← FibrePoint.baseSeries_dvd_iff, FibrePoint.baseSeries_apply, ← P.map_markedSeries,
    X_pow_dvd_iff, X_pow_dvd_iff]
  simp only [coeff_map, _root_.map_eq_zero]

theorem markedSeries_fixedProject (q : Polynomial k) :
    P.markedSeries s (P.fixedProject s q) = (q : PowerSeries k) := by
  have e : (P.markedSeries s).comp (P.fixedProject s) =
      Polynomial.aeval (X : PowerSeries k) := by
    ext1
    rw [AlgHom.comp_apply, fixedProject, Polynomial.aeval_X, Polynomial.aeval_X]
    exact P.markedSeries_parameter s
  rw [← AlgHom.comp_apply, e, Polynomial.aeval_def]
  exact Polynomial.eval₂_C_X_eq_coe

/-- Any finite jet over the ground field is realized by a global function on this chart. -/
theorem markedSeries_approx (y : PowerSeries k) (m : ℕ) :
    ∃ a : P.deckFixed s, X ^ m ∣ P.markedSeries s a - y := by
  refine ⟨P.fixedProject s (trunc m y), ?_⟩
  rw [P.markedSeries_fixedProject, X_pow_dvd_iff]
  intro i hi
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hi, sub_self]

end Langlands.Endoscopy.Weighted.DiagonalPencil
