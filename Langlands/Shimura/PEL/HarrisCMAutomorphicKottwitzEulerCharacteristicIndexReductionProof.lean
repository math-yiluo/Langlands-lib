import Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicIndexReductionStatement
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Coefficients.AlgebraicIrreducibilityExtension
import Langlands.Shimura.LevelHeckeAbsoluteIrreducibility

/-! # Proof of Euler–Poincaré integrality from the Harris index tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal
open Langlands.Shimura.LevelHecke
open Langlands.Cohomology (baseChangeRepresentation isSmooth_baseChangeRepresentation)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Recover divisibility of the alternating dimension sum from equality of weighted traces. -/
private theorem alternatingSum_eq_of_trace {r N n : ℕ} (d : ℕ → ℕ) (m : Fin r → ℕ)
    (h : Fin r → ℕ → ℕ) (z : Fin r → ℤ) (hd : ∀ i, d i = ∑ j, m j * h j i)
    (hn : (n : ℂ) ≠ 0)
    (htrace : ∑ j, (m j : ℂ) * (z j : ℂ) =
      ∑ j, (m j : ℂ) * ((∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (h j i : ℂ)) / (n : ℂ))) :
    (∑ i : Fin N, (-1 : ℤ) ^ i.val * (d i.val : ℤ)) = (n : ℤ) * ∑ j, (m j : ℤ) * z j := by
  have hsum : (((∑ i : Fin N, (-1 : ℤ) ^ i.val * (d i.val : ℤ) : ℤ)) : ℂ) =
      ∑ j, (m j : ℂ) * ∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (h j i : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * (d i : ℤ)) N]
    push_cast
    simp_rw [hd]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  apply Int.cast_injective (α := ℂ)
  rw [hsum]
  push_cast
  rw [htrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by field_simp

set_option maxHeartbeats 700000 in
/-- Compare the two real traces on the family appearing in Matsushima's formula. -/
theorem cmHarrisAutomorphicKottwitzEulerCharacteristicIndexReduction [Module.Finite K W] :
    CMHarrisAutomorphicKottwitzEulerCharacteristicIndexReductionStatement D C ρ := by
  intro hMatsushima hStabilize hReal hdiv hn hρ _ V _ _ πf hadm hirr J
  classical
  have : Module.Finite ℚ A := D.finite_rat
  by_cases hJ : fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup = ⊥
  · have : Subsingleton (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup) :=
      Submodule.subsingleton_iff_eq_bot.mpr hJ
    refine ⟨0, (Finset.sum_eq_zero fun i _ => ?_).trans (mul_zero (n : ℤ)).symm⟩
    exact mul_eq_zero_of_right _ (congrArg (fun d : ℕ => (d : ℤ))
      Module.finrank_zero_of_subsingleton)
  have hfixK : fixedVectors πf J.subgroup ≠ ⊥ :=
    (fixedVectors_baseChange_ne_bot_iff J πf hadm.1 ℂ).mp hJ
  have hirrC : (baseChangeRepresentation ℂ πf).IsIrreducible :=
    isIrreducible_baseChange_of_absolute J πf ℂ hadm hirr hfixK
  have hadmC : Langlands.IsAdmissible (baseChangeRepresentation ℂ πf) := by
    refine ⟨isSmooth_baseChangeRepresentation ℂ hadm.1, fun H => ?_⟩
    have := hadm.2 H
    exact Module.Finite.equiv (fixedVectorsBaseChangeEquiv ℂ πf hadm.1 H.toSubgroup)
  have hρC : IsIrreducibleCoefficient D ρ :=
    ρ.isIrreducible_pointRepresentation_of_absolute (T := ℂ) hρ
  have htests : HarrisKottwitzIndexRealTestsStatement.{0,0,0,0,0} D C ρ := hReal
  refine (htests hρC hn).elim ?_
  intro χ hcentral
  have hχ := hcentral.1
  refine (exists_isHaarMeasure_normOne D.rationalInvolution).elim ?_
  intro μ hμ
  have htestsAtMeasure := hcentral.2 μ hμ
  have hstableMeasures := htestsAtMeasure.1
  refine htestsAtMeasure.2.elim fun f₁ hsecond => hsecond.elim ?_
  intro f₂ htestsData
  have hSO₁ := htestsData.1
  have hSO₂ := htestsData.2.1
  have htrace := htestsData.2.2
  have hfamily := hMatsushima hdiv hn hρC χ hχ (baseChangeRepresentation ℂ πf) hadmC hirrC J hJ
  refine hfamily.elim fun r hP => hP.elim ?_
  intro P hP
  have hpair := hP.1
  have hPreal := hP.2.1
  have hcover := hP.2.2.1
  have hformula := hP.2.2.2
  have hPχ (j : Fin r) := (hPreal j).2.1
  have hIntTrace (j : Fin r) : ∃ z : ℤ, (P j).HasTrace μ f₁.toFun (z : ℂ) :=
    (htrace (P j) (hPχ j)).2.1 (hPreal j).2.2
  let z (j : Fin r) := Classical.choose (hIntTrace j)
  have hz (j : Fin r) := Classical.choose_spec (hIntTrace j)
  have hkey := hStabilize hdiv hn hρC χ hχ μ hμ hstableMeasures
    (baseChangeRepresentation ℂ πf) hadmC hirrC f₁ f₂ hSO₁ hSO₂
    (fun P hP => (htrace P hP).1) r P hpair (fun j => ⟨(hPreal j).1, hPχ j⟩) hcover
    (fun j => (z j : ℂ)) (fun j => eulerPoincare D C ρ (P j) / (n : ℂ)) hz
    (fun j => (htrace (P j) (hPχ j)).2.2.2)
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt C.rank_gt_one).ne'
  exact ⟨_, alternatingSum_eq_of_trace _ (fun j => automorphicMultiplicity D C (P j)
      (baseChangeRepresentation ℂ πf))
    (fun j i => Module.finrank ℂ (relativeCohomology D C ρ (P j) i)) z hformula hn0 hkey⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
