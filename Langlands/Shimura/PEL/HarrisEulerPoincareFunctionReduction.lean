import Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs
import Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction
import Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace
import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization

/-! # The Euler–Poincaré function of Clozel and Delorme from four inputs

The discrete-series packet of `ξ^∨`, the pseudo-coefficients of essentially
discrete-series representations, the vanishing of relative Lie algebra cohomology on
the tempered representations outside the packet, and the passage of Euler–Poincaré
traces from the tempered spectrum to all representations together imply
`HarrisEulerPoincareFunctionStatement`.

The proof follows Clozel and Delorme (1985, pp. 386–387). The test function
`f₀ = ∑ᵢ ep(πᵢ) fᵢ`, where `fᵢ` is a pseudo-coefficient of the packet member `πᵢ` and
`ep(πᵢ)` its Euler–Poincaré characteristic, has trace `ep(π)` on every tempered
representation `π` with central character `χ⁻¹`: on a packet member exactly one
summand contributes, and off the packet both sides vanish. It is finite under left
translation by `K_∞`, so it has a trace on every representation with central
character `χ⁻¹`, and the extension input identifies that trace with `ep(π)`. Averaging
`f₀` over the centre gives a centrally covariant test function with the same traces.

Conversely, the Euler–Poincaré function and the determination of traces by tempered
traces, `HarrisTemperedTraceDeterminationStatement`, imply the extension input. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FiniteVectors Langlands.Analysis.OperatorIdeals
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- A linear combination of test functions with finite-dimensional span under left
translation by `K_∞` has finite-dimensional span under left translation by `K_∞`. -/
theorem isLeftCompactFinite_linearCombination {χ : Subgroup.center G →* ℂˣ}
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → TestFunction σ χ)
    (hf : ∀ i, IsLeftCompactFinite D C (f i).toFun) :
    IsLeftCompactFinite D C (TestFunction.linearCombination c f).toFun := by
  have heq : (TestFunction.linearCombination c f).toFun = ∑ i, c i • (f i).toFun := by
    funext g
    rw [TestFunction.linearCombination_apply, Finset.sum_apply]
    rfl
  rw [heq]
  have key (s : Finset ι) : IsLeftCompactFinite D C (∑ i ∈ s, c i • (f i).toFun) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isFiniteVector_zero _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((hf i).smul (c i)).add ih
  exact key Finset.univ

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

/-- The discrete-series packet of `ξ^∨`, pseudo-coefficients of essentially
discrete-series representations, the vanishing of relative Lie algebra cohomology on
the tempered representations outside the packet, and the passage of Euler–Poincaré
traces from the tempered spectrum to all representations imply the existence of the
Euler–Poincaré function of Clozel and Delorme with fixed central character. -/
def HarrisEulerPoincareFunctionReductionStatement : Prop :=
  HarrisDiscreteSeriesPacketStatement.{u,v,w,a,h} D C ρ →
  HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C →
  HarrisTemperedCohomologyVanishingStatement.{u,v,w,a,h} D C ρ →
  HarrisEulerPoincareTemperedExtensionStatement.{u,v,w,a,h} D C ρ →
  HarrisEulerPoincareFunctionStatement.{u,v,w,a,h} D C ρ

theorem harrisEulerPoincareFunctionReduction :
    HarrisEulerPoincareFunctionReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hpacket hpc hvanish hext hirr χ hχ μ hμ
  obtain ⟨m, packet, -, hdistinct, hmem, hexhaust⟩ := hpacket hirr χ hχ μ hμ
  have hpc' (i : Fin m) := hpc χ μ hμ (packet i) (hmem i).1 (hmem i).2.1
  choose pc hpcfin hpctr using hpc'
  -- The Euler–Poincaré combination of the pseudo-coefficients of the packet.
  let f₀ := TestFunction.linearCombination (fun i => eulerPoincare D C ρ (packet i)) pc
  have hfin : IsLeftCompactFinite D C f₀.toFun :=
    isLeftCompactFinite_linearCombination D C _ pc hpcfin
  -- Its trace on every tempered representation with central character `χ⁻¹`.
  have htemp (Q : RealRepresentation.{u,v,w,h} D C)
      (hQ : HasCentralCharacter σ Q.linearAction χ⁻¹) (hQt : Q.IsTempered μ) :
      Q.HasTrace μ f₀.toFun (eulerPoincare D C ρ Q) := by
    have hH := Q.hasTrace_linearCombination μ (fun i => eulerPoincare D C ρ (packet i)) pc _
      fun i => hpctr i Q hQ hQt
    have hsum : ∑ j, eulerPoincare D C ρ (packet j) *
        (if Q.IsEquivalent (packet j) then (1 : ℂ) else 0) = eulerPoincare D C ρ Q := by
      by_cases hin : ∃ i, Q.IsEquivalent (packet i)
      · obtain ⟨i, hi⟩ := hin
        rw [Finset.sum_eq_single i (fun j _ hji => by
            rw [ite_eq_right fun hj => hdistinct hji (hj.symm.trans hi), mul_zero])
          (fun hi' => absurd (Finset.mem_univ i) hi'), ite_eq_left hi, mul_one]
        exact (RealRepresentation.IsEquivalent.eulerPoincare_eq ρ hi).symm
      · have hnot : ¬ IsPacketMember D C ρ μ χ Q := fun hQm => hin (hexhaust Q hQm)
        rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right fun hj => hin ⟨j, hj⟩, mul_zero],
          eulerPoincare_eq_zero_of_subsingleton D C ρ (hvanish hirr χ hχ μ hμ Q hQ hQt hnot)]
    rwa [hsum] at hH
  -- Its trace on every representation with central character `χ⁻¹`.
  have hall (P : RealRepresentation.{u,v,w,h} D C)
      (hP : HasCentralCharacter σ P.linearAction χ⁻¹) :
      P.HasTrace μ f₀.toFun (eulerPoincare D C ρ P) := by
    have := hμ
    have htc := isTraceClass_integratedTestFunction_of_isFiniteVector D C f₀ P μ hP hfin
    have htr : P.HasTrace μ f₀.toFun (operatorTrace (P.integratedTestFunction μ f₀)) :=
      (hasTrace_iff_integratedTestFunction D C P μ f₀ _).mpr ⟨htc, rfl⟩
    rwa [hext hirr χ hχ μ hμ f₀ hfin htemp P hP _ htr] at htr
  -- Averaging over the centre.
  obtain ⟨f, hcov, hiff⟩ := exists_centrallyCovariant_average D C
    (continuous_coefficientCharacter D ρ hirr χ hχ) f₀
  exact ⟨f, hcov, fun P hP => (hiff μ hμ P hP _).mpr (hall P hP)⟩

/-- Conversely, the Euler–Poincaré function together with the determination of traces by
tempered traces implies the passage of Euler–Poincaré traces from the tempered spectrum
to all representations. -/
theorem harrisEulerPoincareTemperedExtension_of_function
    (hEP : HarrisEulerPoincareFunctionStatement.{u,v,w,a,h} D C ρ)
    (hdet : HarrisTemperedTraceDeterminationStatement.{u,v,w,h} D C) :
    HarrisEulerPoincareTemperedExtensionStatement.{u,v,w,a,h} D C ρ := by
  intro hirr χ hχ μ hμ f _ htemp P hP c hc
  obtain ⟨fEP, hcovEP, htrEP⟩ := hEP hirr χ hχ μ hμ
  obtain ⟨f', hcov', hiff⟩ := exists_centrallyCovariant_average D C
    (continuous_coefficientCharacter D ρ hirr χ hχ) f
  -- The difference of the central average of `f` and the Euler–Poincaré function.
  let g : Bool → TestFunction σ χ := fun b => cond b f' fEP
  let k : Bool → ℂ := fun b => cond b 1 (-1)
  have hHcov : IsCentrallyCovariant D (TestFunction.linearCombination k g) :=
    isCentrallyCovariant_linearCombination D k g fun b => by
      cases b
      · exact hcovEP
      · exact hcov'
  have htraceH (Q : RealRepresentation.{u,v,w,h} D C)
      (hQ : HasCentralCharacter σ Q.linearAction χ⁻¹) (z : ℂ) (hz : Q.HasTrace μ f.toFun z) :
      Q.HasTrace μ (TestFunction.linearCombination k g).toFun (z - eulerPoincare D C ρ Q) := by
    have hH := Q.hasTrace_linearCombination μ k g (fun b => cond b z (eulerPoincare D C ρ Q))
      fun b => by
        cases b
        · exact htrEP Q hQ
        · exact (hiff μ hμ Q hQ z).mpr hz
    have hval : ∑ b, k b * cond b z (eulerPoincare D C ρ Q) = z - eulerPoincare D C ρ Q := by
      simp only [Fintype.sum_bool, k, Bool.cond_true, Bool.cond_false]
      ring
    rwa [hval] at hH
  have h0 := hdet χ μ hμ _ hHcov (fun Q hQ hQt => by
    simpa only [sub_self] using htraceH Q hQ _ (htemp Q hQ hQt)) P hP _ (htraceH P hP c hc)
  exact sub_eq_zero.mp h0

end Langlands.Shimura.KottwitzReal
