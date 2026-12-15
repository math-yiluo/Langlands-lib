import Langlands.BaseChange.CyclicInductionSpectralMatching
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof
import Langlands.Covering.KazhdanPatterson.KPTameCyclicUnitTrace
import Langlands.Covering.KazhdanPatterson.KPEllipticNormCharacter
import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.CyclicNormDeterminant

/-! # Higher rank cyclic unit matching from nonelliptic matching -/

noncomputable section
namespace Langlands.KazhdanPatterson
open BaseChange GeneralLinear MeasureTheory HarmonicAnalysis ValuativeRel JacquetLanglands
open GeneralLinearGroup (integralSubgroup)
open Langlands.QuotientIntegration Langlands.TraceFormula Plancherel
open private det_mem_unitGroup_of_mem_integral determinant_conj from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
open scoped Classical

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The integral subgroup indicator as a test. -/
def kpUnitTest (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : SchwartzBruhat (GeneralLinear n F) :=
  Hecke.TestFunction.characteristic
    ⟨(isCompact_standardMaximalCompact F n).isClosed, isOpen_standardMaximalCompact F n⟩
    (isCompact_standardMaximalCompact F n)

theorem kpUnitTest_apply {n : ℕ} (x : GeneralLinear n F) :
    kpUnitTest F n x = kpIntegralUnitFunction x := by
  change (integralSubgroup (Fin n) (valuation F).integer : Set (GeneralLinear n F)).indicator
    (fun _ => (1 : ℂ)) x = _
  simp only [Set.indicator, kpIntegralUnitFunction, SetLike.mem_coe]

theorem kpUnit_order_zero_iff {n : ℕ} (x : GeneralLinear n F) :
    (determinantOrder F n x).toAdd = 0 ↔ valuation F (determinant x : F) = 1 := by
  rw [← Valuation.mem_unitGroup_iff]
  change _ ↔ determinant x ∈ FML.unitGroup F
  rw [← fieldOrderUnits_ker, MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Multiplicative.ofAdd h, fun h => congrArg Multiplicative.toAdd h⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpUnit_zero_conj {n : ℕ} (x : GeneralLinear n F)
    (hx : valuation F (determinant x : F) ≠ 1) (y : GeneralLinear n F) :
    kpIntegralUnitFunction (y⁻¹ * x * y) = 0 := by
  rw [kpIntegralUnitFunction, ite_eq_right]
  intro h
  have hu := det_mem_unitGroup_of_mem_integral h
  rw [determinant_conj] at hu
  exact hx ((Valuation.mem_unitGroup_iff _ _ _).mp hu)

/-- Both unit orbital integrals vanish away from determinant order zero. -/
theorem kpUnit_match_off_zero {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [ValuativeExtension F E]
    {d m : ℕ} (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d) (κ : Fˣ →* Circle)
    (b : Module.Basis (Fin d) F E) (e₀ : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (x : GeneralLinear m E) (hx : (determinantOrder E m x).toAdd ≠ 0) :
    KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction x := by
  let := hσ.isGalois
  intro μT _ _ μT' _ _ ν ν' _ _ _
  have hH := mt (kpUnit_order_zero_iff x).mpr hx
  have hG : valuation F (determinant (restrictionEmbedding b m x) : F) ≠ 1 := by
    rw [determinant_restrictionEmbedding, Ne, EllipticStar.norm_valuation_one]
    exact hH
  have hOrbG : kappaOrbitalIntegral κ (restrictionEmbedding b m x) ν' kpIntegralUnitFunction = 0 := by
    unfold kappaOrbitalIntegral
    split_ifs with hω
    · have hF : weightedOrbitFunction (κ.comp determinant) (restrictionEmbedding b m x) hω
          kpIntegralUnitFunction = fun _ => 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h y => rw [weightedOrbitFunction_mk, kpUnit_zero_conj _ hG, mul_zero]
      rw [weightedOrbitalIntegral, hF, integral_zero]
    · rfl
  have hF : twistedOrbitFunction (MonoidHom.id _) x kpIntegralUnitFunction = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => exact kpUnit_zero_conj _ hH y
  rw [hOrbG, mul_zero, orbitalIntegral, twistedOrbitalIntegral, hF, integral_zero]

/-- In ranks above one, nonelliptic unit matching implies full matching. -/
def KPTameCyclicHigherRank : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    [ValuativeExtension F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ d → 1 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
    (∀ x, IsRegularSemisimple (restrictionEmbedding b m x) → ¬ IsRegularElliptic x →
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction x) →
    AreKappaMatching b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction

set_option maxHeartbeats 1600000 in
theorem kpTameCyclicHigherRank : KPTameCyclicHigherRank := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ _ _ σ d m hσ hm κ hκ hker b e₀ he₀ heig μG _ μH _ hoff
  have he (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      (n : ℕ) : ⇑(kpUnitTest K n) = kpIntegralUnitFunction := funext kpUnitTest_apply
  rw [← he F (m * d), ← he E m]
  refine cyclicInductionSpectralMatching.{0,0,0,0} F E σ d m hσ (by omega) κ hker b e₀ he₀ heig
    μG μH _ _ ?_ ?_
  · rw [he, he]
    intro x hx ho
    by_cases h : IsRegularElliptic x
    · exact kpUnit_match_off_zero σ hσ κ b e₀ μG μH x (fun hz => ho ⟨h,hz⟩)
    exact hoff x hx h
  intro W _ _ τ hτ hτirr
  obtain ⟨V,_,_,π,hπ,A,c,hπirr,_,hgen,hlift⟩ := cyclicInductionDiscreteSeriesLift.{0,0,0,0}
    F E σ d m hσ (by omega) κ hκ hker b e₀ he₀ heig W τ hτirr hτ
  exact ⟨V,_,_,π,hπ,A,c,hπirr,hlift,kpTameCyclicUnitTrace F E σ d m hσ hm κ hκ hker
    b e₀ he₀ heig W τ V π hπ A c hτirr hτ hπirr hgen hlift μG μH _ _ kpUnitTest_apply kpUnitTest_apply⟩

end Langlands.KazhdanPatterson
