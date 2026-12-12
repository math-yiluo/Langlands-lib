import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisPseudoCoefficientExistenceReduction
import Mathlib.Algebra.Polynomial.Roots

/-! # The regular Harris model from ordinary orbital integrals and character sums -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula
open scoped Classical Matrix TensorProduct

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
local notation "s" => ((-1 : ℂ) ^ (n - 1))

private theorem rootMultiplicity_le_one_of_isRegularSemisimple {γ : G}
    (hγ : IsRegularSemisimple D C γ) (τ : E →+* ℝ) (z : ℂ) :
    (pointMatrices D C γ τ).charpoly.rootMultiplicity z ≤ 1 := by
  rw [← Polynomial.count_roots]
  exact Multiset.nodup_iff_count_le_one.mp (hγ τ) z

/-- Every fixed eigenvalue of a regular semisimple point also has zero contribution to
the signature part of the centralizer exponent. -/
theorem centralizerSign_eq_one_of_isRegularSemisimple {γ : G}
    (hγ : IsRegularSemisimple D C γ) : centralizerSign D C γ = 1 := by
  unfold centralizerSign
  rw [pow_add]
  change compactFormSign D C γ * (-1 : ℂ) ^ (∑ τ : E →+* ℝ,
    ∑ z ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
    if Complex.normSq z = (multiplier σ γ : ℝ) then
      if ∃ x : Fin n → ℂ, pointMatrices D C γ τ *ᵥ x = z • x ∧
        (dotProduct (star x)
          ((signatureMatrix n (if τ = C.distinguished then n - 1 else n)) *ᵥ x)).re < 0
      then (pointMatrices D C γ τ).charpoly.rootMultiplicity z - 1
      else 0
    else 0) = 1
  simp only [compactFormSign_eq_one_of_isRegularSemisimple D C hγ,
    Nat.sub_eq_zero_of_le (rootMultiplicity_le_one_of_isRegularSemisimple D C hγ _ _),
    ite_self, Finset.sum_const_zero, pow_zero, mul_one]

variable {D C} in
/-- The pointwise representative of an operator-trace character. It has the inverse central
covariance, is continuous at regular semisimple points within the regular set, and represents
the existing trace on compactly supported smooth tests on the norm-one section. -/
def RealRepresentation.IsRegularCharacterFunction (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) (Θ : G → ℂ) : Prop :=
  ContinuousOn Θ {γ | IsRegularSemisimple D C γ} ∧
  (∀ (z : Subgroup.center G) (g : G), Θ (z.val * g) = (χ⁻¹ z : ℂ) * Θ g) ∧
  ∀ f : TestFunction σ χ,
    Integrable (fun g : G₁ => f.toFun g * Θ g) μ ∧
    P.HasTrace μ f.toFun (∫ g : G₁, f.toFun g * Θ g ∂μ)

/-- The ordinary regular orbital formula for a signed, centrally covariant
pseudo-coefficient. On the elliptic locus the character is evaluated at the inverse point
and the denominator is the mass of the real slice centralizer for the supplied Haar measure. -/
def HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∀ f : TestFunction σ χ, IsCentrallyCovariant D f →
      (∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        P.HasTrace μ f.toFun (if P.IsEquivalent P₀ then s else 0)) →
      ∃ Θ : G → ℂ, P₀.IsRegularCharacterFunction μ χ Θ ∧
        ∀ γ : G, IsRegularSemisimple D C γ →
        ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
          (¬ IsElliptic D C γ →
            orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun) = 0) ∧
          (IsElliptic D C γ →
            orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun) =
              s * Θ γ⁻¹ / ((O.centralizer Set.univ).toReal : ℂ))

/-- The real and compact slice centralizers of a regular elliptic stable class
have the same volume at the common trace-density scale. -/
def HarrisRegularEllipticCentralizerVolumeStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ γ : G, IsRegularSemisimple D C γ → ∀ e : IsElliptic D C γ,
  ∀ (M : StableClassMeasures D C μ γ) (i : Fin M.size),
    ((M.orbital i).centralizer Set.univ).toReal = ((M.compactForm e).measure Set.univ).toReal

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

/-- The inverse character of one packet member, summed over the ordinary classes of
a regular elliptic stable class, gives the signed trace of the coefficient. -/
def HarrisRegularEllipticCharacterSumStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P₀ →
  ∀ Θ : G → ℂ, P₀.IsRegularCharacterFunction μ χ Θ →
  ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
  ∀ M : StableClassMeasures D C μ γ,
    (∑ i, Θ (M.representatives i)⁻¹) =
      s * LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ)

/-- Ordinary regular orbital values, the elliptic character sum, and the volume
comparison turn the signed and centrally averaged Clozel–Delorme witness into the
regular Harris model. -/
def HarrisRegularPseudoCoefficientModelReductionStatement : Prop :=
  HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C →
  HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement.{u,v,w,h} D C →
  HarrisRegularEllipticCentralizerVolumeStatement D C →
  HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ →
  HarrisRegularPseudoCoefficientModelStatement.{u,v,w,a,h} D C ρ

theorem harrisRegularPseudoCoefficientModelReduction :
    HarrisRegularPseudoCoefficientModelReductionStatement.{u,v,w,a,h} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hPseudo hOrb hVol hSum hρ χ hχ μ hμ P₀ hP₀
  obtain ⟨f, _, hTrace⟩ := hPseudo χ μ hμ P₀ hP₀.1 hP₀.2.1
  let fSigned := scaledTestFunction s f
  have hSigned (P : RealRepresentation.{u,v,w,h} D C)
      (hP : HasCentralCharacter σ P.linearAction χ⁻¹) (hPt : P.IsTempered μ) :
      P.HasTrace μ fSigned.toFun (if P.IsEquivalent P₀ then s else 0) := by
    change P.HasTrace μ (s • f.toFun) (if P.IsEquivalent P₀ then s else 0)
    have h := (hTrace P hP hPt).const_smul s
    by_cases hEq : P.IsEquivalent P₀
    · simpa only [ite_eq_left hEq, mul_one] using h
    · simpa only [ite_eq_right hEq, mul_zero] using h
  obtain ⟨f₀, hCov, hAveraged⟩ :=
    exists_centrallyCovariant_average D C (continuous_coefficientCharacter D ρ hρ χ hχ) fSigned
  have hDelta (P : RealRepresentation.{u,v,w,h} D C)
      (hP : HasCentralCharacter σ P.linearAction χ⁻¹) (hPt : P.IsTempered μ) :
      P.HasTrace μ f₀.toFun (if P.IsEquivalent P₀ then s else 0) :=
    (hAveraged μ hμ P hP _).mpr (hSigned P hP hPt)
  obtain ⟨Θ, hΘ, hValues⟩ := hOrb χ μ hμ P₀ hP₀.1 hP₀.2.1 f₀ hCov hDelta
  refine ⟨f₀, hCov, hDelta, ?_⟩
  intro γ hγ M
  have hReg (i : Fin M.size) : IsRegularSemisimple D C (M.representatives i) :=
    hγ.of_isStablyConjugate D C (M.inStableClass i)
  have hEll (i : Fin M.size) : IsElliptic D C γ ↔ IsElliptic D C (M.representatives i) :=
    isElliptic_iff_of_isStablyConjugate D C (M.inStableClass i)
  constructor
  · intro hn
    unfold stableOrbitalIntegral
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hValues _ (hReg i) _ (M.orbital i)).1 (fun hi => hn ((hEll i).mpr hi)), mul_zero]
  · intro e
    let vol : ℂ := ((M.compactForm e).measure Set.univ).toReal
    have hs : s * s = 1 := by rw [← mul_pow]; norm_num
    calc
      stableOrbitalIntegral D C M f₀.toFun =
          ∑ i, s * Θ (M.representatives i)⁻¹ / vol := by
        unfold stableOrbitalIntegral
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [centralizerSign_eq_one_of_isRegularSemisimple D C (hReg i), one_mul,
          (hValues _ (hReg i) _ (M.orbital i)).2 ((hEll i).mp e), hVol μ hμ γ hγ e M i]
      _ = (s * ∑ i, Θ (M.representatives i)⁻¹) / vol := by
        rw [Finset.mul_sum, Finset.sum_div]
      _ = compactFormSign D C γ *
          LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) / vol := by
        rw [hSum hρ χ hχ μ hμ P₀ hP₀ Θ hΘ γ hγ e M,
          ← mul_assoc, hs, one_mul, compactFormSign_eq_one_of_isRegularSemisimple D C hγ,
          one_mul]

end Langlands.Shimura.KottwitzReal
