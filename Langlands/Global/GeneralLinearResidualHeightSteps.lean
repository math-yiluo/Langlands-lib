import Langlands.Global.GlobalPlaceTopologyFacts
import Langlands.Global.FiniteAdeleSplit
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge

/-! # Incommensurable logarithmic steps at good places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
open Filter CompletionPadic
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

/-- The step size in the logarithmic height equations at a finite place. -/
def heightLogStep (v : FinitePlace F) : ℝ :=
  Real.log ((padicField v).canonicalTopologicalData.residueCardinality : ℝ)

theorem heightLogStep_eq (v : FinitePlace F) :
    heightLogStep v = Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [heightLogStep, ← topologicalData_eq_canonicalTopologicalData, HeckeEulerProduct.residueCardinality_eq]

theorem heightLogStep_pos (v : FinitePlace F) : 0 < heightLogStep v :=
  Real.log_pos (by exact_mod_cast (padicField v).canonicalTopologicalData.residueCardinality_gt_one)

private theorem absNorm_gt_one (v : FinitePlace F) : 1 < Ideal.absNorm v.asIdeal := by
  rw [← HeckeEulerProduct.residueCardinality_eq]
  exact (topologicalData v).residueCardinality_gt_one

theorem irrational_heightLogStep_ratio {v w : FinitePlace F}
    (h : (Ideal.absNorm w.asIdeal : 𝓞 F) ∉ v.asIdeal) :
    Irrational (heightLogStep v / heightLogStep w) := by
  rintro ⟨r, hr⟩
  have hpos : (0 : ℝ) < r := hr.symm ▸ div_pos (heightLogStep_pos v) (heightLogStep_pos w)
  have hnum := Rat.num_pos.mpr (show 0 < r by exact_mod_cast hpos)
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def, div_eq_div_iff hden.ne' (heightLogStep_pos w).ne',
    heightLogStep_eq, heightLogStep_eq] at hr
  have he : Ideal.absNorm v.asIdeal ^ r.den = Ideal.absNorm w.asIdeal ^ r.num.toNat := by
    have hv : (0 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast (zero_lt_one.trans (absNorm_gt_one v))
    have hw : (0 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast (zero_lt_one.trans (absNorm_gt_one w))
    have hlog : Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ r.den) =
        Real.log ((Ideal.absNorm w.asIdeal : ℝ) ^ r.num.toNat) := by
      rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast (R := ℝ) r.num.toNat, Int.toNat_of_nonneg hnum.le]
      exact (mul_comm _ _).trans hr.symm
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hv _)) (Set.mem_Ioi.mpr (pow_pos hw _)) hlog
  apply h
  apply v.isPrime.mem_of_pow_mem r.num.toNat
  rw [← Nat.cast_pow, ← he, Nat.cast_pow]
  exact v.asIdeal.pow_mem_of_mem (Ideal.absNorm_mem _) _ r.den_pos

/-- Any cofinite condition admits two places with incommensurable logarithmic steps. -/
theorem exists_irrational_heightLogSteps {P : FinitePlace F → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    ∃ v w, P v ∧ P w ∧ Irrational (heightLogStep v / heightLogStep w) := by
  let : Infinite (FinitePlace F) := numberField_finitePlaces_infinite F
  obtain ⟨w, hw⟩ := hP.exists
  have hs : {v : FinitePlace F | (Ideal.absNorm w.asIdeal : 𝓞 F) ∈ v.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (finite_natCast_mem_asIdeal F _ (zero_lt_one.trans (absNorm_gt_one w)).ne')
  obtain ⟨v, hv, h⟩ := (hP.and hs.eventually_cofinite_notMem).exists
  exact ⟨v, w, hv, hw, irrational_heightLogStep_ratio h⟩

end Langlands.Global.GeneralLinearResidual
