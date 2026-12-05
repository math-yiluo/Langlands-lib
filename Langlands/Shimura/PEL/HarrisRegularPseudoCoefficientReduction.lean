import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants

/-! # The regular case of Kottwitz's Lemma 3.1 from one signed pseudo-coefficient

Kottwitz computes the stable orbital integrals of a signed pseudo-coefficient at
regular semisimple points by observing that they depend only on its traces on
tempered representations, which are prescribed, and then evaluating them for one
convenient function with these traces. The module states the two inputs as
propositions in the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`:

* `HarrisTemperedTraceRegularOrbitalStatement`: a centrally covariant test function
  whose traces vanish on every tempered representation with central character `χ⁻¹`
  has vanishing orbital integrals at every regular semisimple point;
* `HarrisRegularPseudoCoefficientModelStatement`: every packet member has a centrally
  covariant test function with the signed delta traces on tempered representations
  and Kottwitz's stable orbital values at every regular semisimple point.

It proves that together they imply `HarrisRegularPseudoCoefficientStableOrbitalStatement`
and does not prove the two propositions. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula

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

/-- Harish-Chandra's determination of regular orbital integrals by tempered traces:
a test function, covariant under the whole real centre by `χ`, whose trace vanishes
on every tempered representation with central character `χ⁻¹` has vanishing orbital
integral at every regular semisimple point, for every choice of orbital measures. -/
def HarrisTemperedTraceRegularOrbitalStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, IsCentrallyCovariant D f →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ → P.HasTrace μ f.toFun 0) →
    ∀ γ : G, IsRegularSemisimple D C γ →
    ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
      orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun) = 0

open scoped Classical

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- One signed pseudo-coefficient with the regular stable orbital values: for an
irreducible coefficient with central character `χ`, every packet member has a test
function, covariant under the whole real centre by `χ`, whose trace is `(-1)^(n-1)` on
that member and `0` on every other tempered representation with central character
`χ⁻¹`, and which has Kottwitz's stable orbital values at every regular semisimple
point. -/
def HarrisRegularPseudoCoefficientModelStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P₀ →
    ∃ f₀ : TestFunction σ χ, IsCentrallyCovariant D f₀ ∧
      (∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        P.HasTrace μ f₀.toFun (if P.IsEquivalent P₀ then (-1 : ℂ) ^ (n - 1) else 0)) ∧
      HasRegularStableOrbitalValues D C ρ μ f₀.toFun

/-- The model proposition follows from the regular case of Kottwitz's Lemma 3.1 and the
existence of centrally covariant signed pseudo-coefficients, so it asks for nothing
beyond these two propositions. -/
theorem harrisRegularPseudoCoefficientModel_of_regular [FiniteDimensional L W]
    (hex : HarrisPseudoCoefficientExistenceStatement.{u,v,w,a,h} D C ρ)
    (hreg : HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ) :
    HarrisRegularPseudoCoefficientModelStatement.{u,v,w,a,h} D C ρ := by
  let _ : Module.Finite ℚ A := D.finite_rat
  intro hρ χ hχ μ hμ P₀ hP₀
  obtain ⟨f, hcov, htr⟩ := hex hρ χ hχ μ hμ P₀ hP₀
  exact ⟨f, hcov, htr.1, hreg hρ χ hχ μ hμ P₀ f hP₀ hcov htr⟩

/-- The determination of regular orbital integrals by tempered traces and one signed
pseudo-coefficient with the regular stable orbital values together imply the regular
case of Kottwitz's Lemma 3.1. -/
def HarrisRegularPseudoCoefficientReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisTemperedTraceRegularOrbitalStatement.{u,v,w,h} D C →
  HarrisRegularPseudoCoefficientModelStatement.{u,v,w,a,h} D C ρ →
  HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ

/-- Stable conjugacy preserves regular semisimplicity. -/
theorem IsRegularSemisimple.of_isStablyConjugate {γ δ : G} (hγ : IsRegularSemisimple D C γ)
    (h : IsStablyConjugate D γ δ) : IsRegularSemisimple D C δ := by
  intro τ
  rw [← charpoly_eq_of_isStablyConjugate D C h τ]
  exact hγ τ

theorem harrisRegularPseudoCoefficientReduction [FiniteDimensional L W] :
    HarrisRegularPseudoCoefficientReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hT hE
  let _ : Module.Finite ℚ A := D.finite_rat
  intro hρ χ hχ μ hμ P₀ f hP₀ hcov htr γ hγ
  obtain ⟨f₀, hcov₀, htr₀, hval₀⟩ := hE hρ χ hχ μ hμ P₀ hP₀
  -- The difference `f - f₀` has vanishing tempered traces.
  let c : Fin 2 → ℂ := ![1, -1]
  let φ : Fin 2 → TestFunction σ χ := ![f, f₀]
  let g := TestFunction.linearCombination c φ
  have hgcov : IsCentrallyCovariant D g :=
    isCentrallyCovariant_linearCombination D c φ (Fin.forall_fin_two.2 ⟨hcov, hcov₀⟩)
  have hgtr : ∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ → P.HasTrace μ g.toFun 0 := by
    intro P hP hPt
    have h2 := RealRepresentation.hasTrace_linearCombination P μ c φ
      (fun _ => if P.IsEquivalent P₀ then (-1 : ℂ) ^ (n - 1) else 0)
      (Fin.forall_fin_two.2 ⟨htr.1 P hP hPt, htr₀ P hP hPt⟩)
    simpa [c, Fin.sum_univ_two] using h2
  -- Hence `f` and `f₀` have the same orbital integrals at every representative.
  intro M
  have hsame : stableOrbitalIntegral D C M f.toFun = stableOrbitalIntegral D C M f₀.toFun := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hreg : IsRegularSemisimple D C (M.representatives i) :=
      IsRegularSemisimple.of_isStablyConjugate D C hγ (M.inStableClass i)
    have hz := hT χ μ hμ g hgcov hgtr (M.representatives i) hreg _ (M.orbital i)
    have hfun (q : orbitalQuotient D (M.representatives i)) :
        twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
            (orbitalTest D (M.representatives i) g.toFun) q =
          twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
              (orbitalTest D (M.representatives i) f.toFun) q -
            twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
              (orbitalTest D (M.representatives i) f₀.toFun) q := by
      induction q using Quotient.inductionOn with
      | h x =>
        simp only [twistedOrbitFunction_mk, orbitalTest, g,
          TestFunction.linearCombination_apply, Fin.sum_univ_two, c, φ]
        simp [sub_eq_add_neg]
    change ∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
      (orbitalTest D (M.representatives i) g.toFun) q ∂(M.orbital i).quotient = 0 at hz
    simp_rw [hfun] at hz
    rw [integral_sub
      (integrable_orbitalTest_of_isSemisimple D C f _ (M.semisimple i) (M.orbital i))
      (integrable_orbitalTest_of_isSemisimple D C f₀ _ (M.semisimple i) (M.orbital i)),
      sub_eq_zero] at hz
    exact hz
  rw [hsame]
  exact hval₀ γ hγ M

end Langlands.Shimura.KottwitzReal
