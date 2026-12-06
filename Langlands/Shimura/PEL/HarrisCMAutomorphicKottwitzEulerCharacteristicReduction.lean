import Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicStatement
import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationStatement
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketCountStatement
import Langlands.Shimura.PEL.HarrisKottwitzPacketAverage
import Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction
import Langlands.Shimura.PEL.HarrisKottwitzComponentCount
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Coefficients.AlgebraicIrreducibilityExtension
import Langlands.Shimura.LevelHeckeAbsoluteIrreducibility

/-! # Kottwitz's Euler–Poincaré integrality for Harris automorphic forms from its inputs

Matsushima's formula for the Hecke multiplicities
(`CMHarrisAutomorphicMatsushimaHeckeStatement`), Kottwitz's pseudo-stabilization
(`HarrisKottwitzPseudoStabilizationStatement`), the count of the discrete-series packet
(`HarrisDiscreteSeriesPacketCountStatement`) and the real test functions
(`HarrisKottwitzRealTestsStatement`) imply
`CMHarrisAutomorphicKottwitzEulerCharacteristicStatement`. This implication is
`CMHarrisAutomorphicKottwitzEulerCharacteristicReductionStatement` and its proof is
`cmHarrisAutomorphicKottwitzEulerCharacteristicReduction`. The proof uses
`harrisKottwitzComponentCount` to compute the component factor of `G(ℝ)/Z(ℝ)`.

See `HarrisCMAutomorphicKottwitzEulerCharacteristicReduction.md`.
-/

noncomputable section

open MeasureTheory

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

/-- The alternating sum of a family of dimensions `d i = ∑_j m j · h j i`, cast to `ℂ`. -/
private theorem alternatingSum_cast {r N : ℕ} (d : ℕ → ℕ) (m : Fin r → ℕ) (h : Fin r → ℕ → ℕ)
    (hd : ∀ i, d i = ∑ j, m j * h j i) :
    (((∑ i : Fin N, (-1 : ℤ) ^ i.val * (d i.val : ℤ) : ℤ)) : ℂ) =
      ∑ j, (m j : ℂ) * ∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (h j i : ℂ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * (d i : ℤ)) N]
  push_cast
  simp_rw [hd]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- An integral trace equal to a weighted sum of Euler characteristics divided by `n`
gives an integer quotient for the alternating sum. -/
private theorem alternatingSum_eq_of_trace {r N n : ℕ} (d : ℕ → ℕ) (m : Fin r → ℕ)
    (h : Fin r → ℕ → ℕ) (z : Fin r → ℤ) (hd : ∀ i, d i = ∑ j, m j * h j i)
    (hn : (n : ℂ) ≠ 0)
    (htrace : ∑ j, (m j : ℂ) * (z j : ℂ) =
      ∑ j, (m j : ℂ) * ((∑ i ∈ Finset.range N, (-1 : ℂ) ^ i * (h j i : ℂ)) / (n : ℂ))) :
    (∑ i : Fin N, (-1 : ℤ) ^ i.val * (d i.val : ℤ)) = (n : ℤ) * ∑ j, (m j : ℤ) * z j := by
  apply Int.cast_injective (α := ℂ)
  rw [alternatingSum_cast d m h hd]
  push_cast
  rw [htrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by field_simp

/-- Matsushima's formula for the Hecke multiplicities, Kottwitz's pseudo-stabilization, the
count of the discrete-series packet and the real test functions together imply Kottwitz's
Euler–Poincaré integrality for the automorphic forms of the Harris group. -/
def CMHarrisAutomorphicKottwitzEulerCharacteristicReductionStatement [Module.Finite K W] :
    Prop :=
  CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ →
  (∀ [Algebra K ℂ], HarrisKottwitzPseudoStabilizationStatement.{0,0,0,0,0} D C ρ) →
  (∀ [Algebra K ℂ], HarrisDiscreteSeriesPacketCountStatement.{0,0,0,0,0} D C ρ) →
  (∀ [Algebra K ℂ], HarrisKottwitzRealTestsStatement.{0,0,0,0,0} D C ρ) →
  CMHarrisAutomorphicKottwitzEulerCharacteristicStatement D C ρ

set_option maxHeartbeats 700000 in
theorem cmHarrisAutomorphicKottwitzEulerCharacteristicReduction [Module.Finite K W] :
    CMHarrisAutomorphicKottwitzEulerCharacteristicReductionStatement D C ρ := by
  intro hS1 hS2 hS3 hRT hdiv hn hρ _ V _ _ πf hadm hirr J
  classical
  have : Module.Finite ℚ A := D.finite_rat
  by_cases hJ : fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup = ⊥
  · -- No `J`-fixed vectors: every Hecke-linear map out of the zero module is zero.
    have : Subsingleton (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup) :=
      Submodule.subsingleton_iff_eq_bot.mpr hJ
    refine ⟨0, (Finset.sum_eq_zero fun i _ => ?_).trans (mul_zero (n : ℤ)).symm⟩
    exact mul_eq_zero_of_right _ (congrArg (fun d : ℕ => (d : ℤ))
      Module.finrank_zero_of_subsingleton)
  -- The complex finite part is irreducible and admissible.
  have hfixK : fixedVectors πf J.subgroup ≠ ⊥ :=
    (fixedVectors_baseChange_ne_bot_iff J πf hadm.1 ℂ).mp hJ
  have hirrC : (baseChangeRepresentation ℂ πf).IsIrreducible :=
    isIrreducible_baseChange_of_absolute J πf ℂ hadm hirr hfixK
  have hadmC : Langlands.IsAdmissible (baseChangeRepresentation ℂ πf) := by
    refine ⟨isSmooth_baseChangeRepresentation ℂ hadm.1, fun H => ?_⟩
    have := hadm.2 H
    exact Module.Finite.equiv (fixedVectorsBaseChangeEquiv ℂ πf hadm.1 H.toSubgroup)
  -- The coefficient is irreducible over `ℂ`.
  have hρC : IsIrreducibleCoefficient D ρ :=
    ρ.isIrreducible_pointRepresentation_of_absolute (T := ℂ) hρ
  -- The real test functions at a Haar measure on the norm-one slice.
  have htests : HarrisKottwitzRealTestsStatement.{0,0,0,0,0} D C ρ := hRT
  have hcharacters := htests hρC
  refine Exists.elim hcharacters.2.2 ?_
  intro χ hcentral
  have hχ := hcentral.1
  have hμall := hcentral.2
  refine (exists_isHaarMeasure_normOne D.rationalInvolution).elim ?_
  intro μ hμ
  have htestsAtMeasure := hμall μ hμ
  have hstableMeasures := htestsAtMeasure.1
  refine htestsAtMeasure.2.elim fun m hpacket => hpacket.elim fun packet hfunctions =>
    hfunctions.elim ?_
  intro f hdata
  have hm := hdata.1
  have hdistinct := hdata.2.1
  have hmem := hdata.2.2.1
  have hexhaust := hdata.2.2.2.1
  have hf := hdata.2.2.2.2.1
  have havg := hdata.2.2.2.2.2.1
  have h32 := hdata.2.2.2.2.2.2
  -- The automorphic family of Matsushima's formula.
  have hfamily := hS1 hdiv hn hρC χ hχ (baseChangeRepresentation ℂ πf) hadmC hirrC J hJ
  refine hfamily.elim fun r hP => hP.elim ?_
  intro P hP
  have hpair := hP.1
  have hPreal := hP.2.1
  have hPχ (j : Fin r) := (hPreal j).2.1
  have hPdual (j : Fin r) := (hPreal j).2.2
  have hcover := hP.2.2.1
  have hformula := hP.2.2.2
  let k : Fin m := ⟨0, hm⟩
  -- Integer traces of the `k`-th signed pseudo-coefficient on the family.
  have hIntTrace (j : Fin r) : ∃ z : ℤ, (P j).HasTrace μ (f k).toFun (z : ℂ) :=
    ((hf k).1.2 (P j) (hPχ j)).2 (hPdual j)
  let z (j : Fin r) := Classical.choose (hIntTrace j)
  have hz (j : Fin r) := Classical.choose_spec (hIntTrace j)
  -- The packet average as a test function.
  let f₂ : TestFunction D.rationalInvolution χ :=
    TestFunction.linearCombination (fun _ : Fin m => (m : ℂ)⁻¹) f
  have hf₂ : f₂.toFun = packetAverage D f := by
    funext g
    simp only [f₂, TestFunction.linearCombination_apply, packetAverage, Finset.mul_sum]
  have hstab₂ : HasStableOrbitalValues D C ρ μ f₂.toFun := hf₂ ▸ havg
  have hvanish (Q : RealRepresentation.{0,0,0,0} D C)
      (hQ : HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹)
      (hnd : ¬ HasDualInfinitesimalCharacter D C ρ Q) :
      Q.HasTrace μ (f k).toFun 0 ∧ Q.HasTrace μ f₂.toFun 0 := by
    refine ⟨((hf k).1.2 Q hQ).1 hnd, ?_⟩
    have h := hasTrace_packetAverage D C Q μ f (fun _ => 0)
      (fun i => ((hf i).1.2 Q hQ).1 hnd)
    rw [hf₂]
    simpa only [Finset.sum_const_zero, mul_zero] using h
  have hep (j : Fin r) : (P j).HasTrace μ f₂.toFun
      (eulerPoincare D C ρ (P j) / ((m * componentCount D.rationalInvolution : ℕ) : ℂ)) := by
    rw [hf₂]
    exact (h32 (P j) (hPχ j)).2
  -- Kottwitz's pseudo-stabilization compares the two automorphic traces.
  have hkey := hS2 hdiv hn hρC χ hχ μ hμ hstableMeasures
    (baseChangeRepresentation ℂ πf) hadmC hirrC (f k) f₂
    (hf k).2 hstab₂ hvanish r P hpair (fun j => ⟨(hPreal j).1, hPχ j⟩) hcover
    (fun j => (z j : ℂ))
    (fun j => eulerPoincare D C ρ (P j) /
      ((m * componentCount D.rationalInvolution : ℕ) : ℂ)) hz hep
  -- `N_∞ = n`.
  have hN : m * componentCount D.rationalInvolution = n := by
    rw [hS3 hn hρC χ hχ μ hμ m packet hdistinct hmem hexhaust,
      harrisKottwitzComponentCount D C hn, mul_one]
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt C.rank_gt_one).ne'
  rw [hN] at hkey
  have hcertificate := alternatingSum_eq_of_trace _ (fun j => automorphicMultiplicity D C (P j)
      (baseChangeRepresentation ℂ πf))
    (fun j i => Module.finrank ℂ (relativeCohomology D C ρ (P j) i)) z hformula hn0 hkey
  exact ⟨_, hcertificate⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
