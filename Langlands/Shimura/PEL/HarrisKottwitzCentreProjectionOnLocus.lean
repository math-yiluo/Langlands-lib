import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCentreStableAverage
import Langlands.Analysis.OperatorTraceProof

/-! # Central projection on a locus preserved by the compact centre -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open scoped Classical TensorProduct Topology

namespace Langlands.Shimura.KottwitzReal

/-- The identically zero real test function for any central character. -/
def TestFunction.zero {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) : TestFunction σ χ :=
  ⟨fun _ => 0, AlgebraInvolution.isSmoothReal_const 0,
    by simp [HasCompactSupport, tsupport], fun _ _ => (mul_zero _).symm⟩

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Z₁" => ↥(Subgroup.center G ⊓ normOne σ)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [IsScalarTower E F A] in
/-- Every central character of a nonzero coefficient representation is continuous. -/
theorem continuous_coefficientCharacter_of_nontrivial [Nontrivial (ℂ ⊗[L] W)]
    {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) : Continuous χ := by
  let : Module.Finite ℚ A := D.finite_rat
  let V := ℂ ⊗[L] W
  let : TopologicalSpace V := moduleTopology ℂ V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hchange : Continuous (AlgebraInvolution.pointsMap σ j) :=
    AlgebraInvolution.continuous_pointsMap σ j Complex.continuous_ofReal
  have htower : Continuous (AlgebraInvolution.towerPoints σ L ℂ) :=
    AlgebraInvolution.continuous_towerPoints σ L ℂ
  have hc : Continuous fun z : Subgroup.center G => l (D.coefficientRepresentation ρ z v) :=
    (IsModuleTopology.continuous_of_linearMap l).comp
      ((ρ.continuous_act v).comp (htower.comp (hchange.comp continuous_subtype_val)))
  have hval (z : Subgroup.center G) : l (D.coefficientRepresentation ρ z v) = (χ z : ℂ) := by
    rw [hχ z v, map_smul, hl, smul_eq_mul, mul_one]
  simp_rw [hval] at hc
  rw [Units.continuous_iff]
  refine ⟨hc, ?_⟩
  change Continuous fun z : Subgroup.center G => (((χ z)⁻¹ : ℂˣ) : ℂ)
  simp_rw [Units.val_inv_eq_inv_val]
  exact hc.inv₀ (fun z => (χ z).ne_zero)

private theorem subsingleton_relativeCohomology_of_subsingleton [Subsingleton (ℂ ⊗[L] W)]
    (P : RealRepresentation D C) (i : ℕ) :
    Subsingleton (relativeCohomology D C ρ P i) := by
  let pair := D.archimedeanPair C
  let α := P.compactAction.tprod (D.coefficientKRepresentation C ρ)
  let π := Langlands.Archimedean.lieTensorRepresentation P.lie (D.coefficientLie ρ)
  let : Subsingleton (pair.cocycles α π i) := ⟨fun x y =>
    Subtype.ext (AlternatingMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact inferInstanceAs (Subsingleton (pair.cohomology α π i))

/-- Compact central projection preserves the stable orbital formula on any locus
closed under compact central translation, together with the Euler–Poincaré trace formula. -/
theorem exists_centrallyCovariant_with_stableOrbitalValuesAt_and_traces
    [Module.Finite ℚ A] {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] (f : TestFunction σ χ) (N : ℕ)
    {S : G → Prop} (htranslate : ∀ (z : Z₁) (γ : G), S γ → S (z.val * γ))
    (hstable : ∀ γ : G, S γ → HasStableOrbitalValuesAt D C ρ μ f.toFun γ)
    (htrace : ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.HasTrace μ f.toFun (eulerPoincare D C ρ P / (N : ℂ))) :
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧
      (∀ γ : G, S γ → HasStableOrbitalValuesAt D C ρ μ f'.toFun γ) ∧
      ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.HasTrace μ f'.toFun (eulerPoincare D C ρ P / (N : ℂ)) := by
  by_cases hV : Nontrivial (ℂ ⊗[L] W)
  · let : Nontrivial (ℂ ⊗[L] W) := hV
    let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
    let : MeasurableSpace Z₁ := borel Z₁
    let : BorelSpace Z₁ := ⟨rfl⟩
    let : CompactSpace Z₁ := compactSpace_centreNormOne D C
    let ν : Measure Z₁ := haarMeasure ⊤
    let : IsHaarMeasure ν := isHaarMeasure_haarMeasure _
    let : IsProbabilityMeasure ν := ⟨by
      have h := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Z₁))
      rw [TopologicalSpace.PositiveCompacts.coe_top] at h
      exact h⟩
    have hcont := continuous_coefficientCharacter_of_nontrivial D ρ hχ
    refine ⟨centralAverageTestFunction D C ν hcont f,
      isCentrallyCovariant_centralAverageTestFunction D C ν hcont f,
      ?_, ?_⟩
    · intro γ hγ
      exact hasStableOrbitalValuesAt_centralAverageTestFunction D C ν hcont f ρ hχ
        (fun z => hstable _ (htranslate z γ hγ))
    · intro P hP
      exact (hasTrace_centralAverageTestFunction_iff D C ν hcont f μ hP _).mpr (htrace P hP)
  · let : Subsingleton (ℂ ⊗[L] W) := not_nontrivial_iff_subsingleton.mp hV
    let zeroTest := TestFunction.zero σ χ
    refine ⟨zeroTest, fun _ _ => (mul_zero _).symm, ?_, ?_⟩
    · intro γ _ M
      have hz (i : Fin M.size) :
          twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
            (orbitalTest D (M.representatives i) zeroTest.toFun) = (fun _ => 0) := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => rfl
      have hs : stableOrbitalIntegral D C M zeroTest.toFun = 0 := by
        unfold stableOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
        simp only [hz, integral_zero, mul_zero, Finset.sum_const_zero]
      refine ⟨fun _ => hs, fun _ => ?_⟩
      have hact : D.coefficientRepresentation ρ γ = 0 := Subsingleton.elim _ _
      simp [hs, hact]
    · intro P _
      rw [eulerPoincare_eq_zero_of_subsingleton D C ρ
        (subsingleton_relativeCohomology_of_subsingleton D C ρ P), zero_div]
      refine ⟨0, isTraceClass_zero, operatorTrace_zero, fun x => ?_⟩
      simp [zeroTest, TestFunction.zero]

end Langlands.Shimura.KottwitzReal
