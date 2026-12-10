import Langlands.Analysis.ConvergentPowerSeries.Taylor
import Langlands.Analysis.SeveralComplex.HolomorphicCompactRestriction
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # Taylor coefficients on the space of holomorphic functions -/

open Filter Topology
open scoped BigOperators

noncomputable section

namespace Langlands.Analysis.SeveralComplex

open ConvergentPowerSeries

variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ}

/-- The convergent Taylor series of a function analytic at `x`, in coordinates
centered at `x`. -/
def analyticTaylor {g : (Fin d → ℂ) → ℂ} (hg : AnalyticAt ℂ g x) :
    convergentSubalgebra (Fin d) :=
  ⟨(exists_isConvergent_of_analyticAt hg).choose,
    (exists_isConvergent_of_analyticAt hg).choose_spec.1⟩

theorem eval_analyticTaylor {g : (Fin d → ℂ) → ℂ} (hg : AnalyticAt ℂ g x) :
    (fun z => eval (analyticTaylor hg).1 z) =ᶠ[𝓝 0] fun z => g (x + z) :=
  (exists_isConvergent_of_analyticAt hg).choose_spec.2

/-- The Taylor series depends only on the analytic germ. -/
theorem analyticTaylor_eq_of_eventuallyEq {g h : (Fin d → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (he : g =ᶠ[𝓝 x] h) :
    analyticTaylor hg = analyticTaylor hh := by
  have ha : Continuous fun z : Fin d → ℂ => x + z := continuous_const.add continuous_id
  have ht : (fun z => g (x + z)) =ᶠ[𝓝 0] fun z => h (x + z) :=
    he.comp_tendsto (by simpa using (ha.continuousAt (x := 0)).tendsto)
  exact Subtype.ext ((analyticTaylor hg).2.eq_of_eval_eventuallyEq (analyticTaylor hh).2
    ((eval_analyticTaylor hg).trans (ht.trans (eval_analyticTaylor hh).symm)))

private theorem sum_taylorCoeff_perm (P : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ)
    {k : ℕ} (α : Fin d →₀ ℕ) (e : Equiv.Perm (Fin k)) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin k → Fin d => tupleExponent s = α),
        P k (fun j => Pi.single (s (e j)) 1)) = taylorCoeff P k α := by
  classical
  have he (s : Fin k → Fin d) : tupleExponent (s ∘ e) = tupleExponent s := by
    simpa [tupleExponent, Function.comp_def] using
      Equiv.sum_comp e (fun j => Finsupp.single (s j) (1 : ℕ))
  rw [taylorCoeff, Finset.sum_filter, Finset.sum_filter]
  let E : (Fin k → Fin d) ≃ (Fin k → Fin d) := Equiv.arrowCongr e.symm (Equiv.refl _)
  let a (s : Fin k → Fin d) := if tupleExponent s = α then
    P k (fun j => Pi.single (s j) 1) else 0
  calc
    _ = ∑ s, a (E s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = (if tupleExponent (s ∘ e) = α then
        P k (fun j => Pi.single (s (e j)) 1) else 0)
      simp [he]
    _ = ∑ s, a s := Equiv.sum_comp E a
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : tupleExponent s = α <;> simp [a, hs]
      congr 1
      funext j i
      by_cases hi : s j = i <;> simp [hi]

/-- A Taylor coefficient is the sum of the corresponding evaluations of the
iterated derivative, divided by the number of permutations of its arguments. -/
theorem coeff_analyticTaylor {g : (Fin d → ℂ) → ℂ} (hg : AnalyticAt ℂ g x)
    (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (analyticTaylor hg).1 =
      (∑ s ∈ Finset.univ.filter (fun s : Fin α.degree → Fin d => tupleExponent s = α),
        iteratedFDeriv ℂ α.degree g x (fun j => Pi.single (s j) 1)) /
        (Fintype.card (Equiv.Perm (Fin α.degree)) : ℂ) := by
  classical
  obtain ⟨P, hP⟩ := hg
  have hEval : eval (ofFormalMultilinearSeries P) =ᶠ[𝓝 0] fun z => g (x + z) :=
    HasFPowerSeriesAt.eval_ofFormalMultilinearSeries_eventuallyEq hP
  have he : (analyticTaylor (show AnalyticAt ℂ g x from ⟨P, hP⟩)).1 =
      ofFormalMultilinearSeries P :=
    (analyticTaylor _).2.eq_of_eval_eventuallyEq
      (isConvergent_ofFormalMultilinearSeries hP.radius_pos)
      ((eval_analyticTaylor _).trans hEval.symm)
  rw [he, coeff_ofFormalMultilinearSeries]
  obtain ⟨r, hr⟩ := hP
  have hm : (Fintype.card (Equiv.Perm (Fin α.degree)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (eq_div_iff hm).mpr
  simp_rw [hr.iteratedFDeriv_eq_sum_of_completeSpace]
  rw [Finset.sum_comm]
  simp_rw [sum_taylorCoeff_perm]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- Each Taylor coefficient at an interior point varies continuously in the
compact-open topology on holomorphic functions. -/
theorem continuous_holomorphicTaylorCoeff (hU : IsOpen U) (x : U) (α : Fin d →₀ ℕ) :
    Continuous fun f : holomorphicFunctions U =>
      MvPowerSeries.coeff α
        (analyticTaylor (analyticAt_of_differentiableOn hU f.2 x.2)).1 := by
  simp_rw [coeff_analyticTaylor]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro s _
  exact (ContinuousMultilinearMap.apply ℂ _ ℂ (fun j => Pi.single (s j) 1)).continuous.comp
    (continuous_holomorphicIteratedFDeriv hU x α.degree)

end Langlands.Analysis.SeveralComplex
