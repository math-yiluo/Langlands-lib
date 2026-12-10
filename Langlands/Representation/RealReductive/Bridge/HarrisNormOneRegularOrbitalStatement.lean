import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationStatement
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Shimura.PEL.HarrisRegularEllipticClasses

/-! # The regular stable orbital sum on the Harris norm-one realization -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)

/-- Regular orbital vanishing transfers from the norm-one group. At an elliptic
point the regular stable sum is indexed by the compact diagonal orders, with
the compact-form centralizer mass in each term. Restoring the scalar gives
points in the original stable class. -/
def HarrisNormOneRegularOrbitalStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let e := harrisNormOneSectionEquiv D C
  (3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished) →
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (γ : G) (M : StableClassMeasures D C μ γ), IsRegularSemisimple D C γ →
    (¬ IsElliptic D C γ →
      ∀ (χ : Subgroup.center G →* ℂˣ) (f : KottwitzReal.TestFunction σ χ)
        (f₀ : (R).zeroGroup → ℂ),
        (∀ g : G₁, f₀ (e g) = f.toFun g) →
        (∀ δ : (S).zeroGroup, (S).IsRegular (δ : (R).zeroGroup) →
          ¬ (S).IsEllipticRegular (δ : (R).zeroGroup) →
          ∀ m : OrbitalMeasureData (harrisNormOneMeasure D C μ) δ,
            orbitalIntegralOn m (fun x => f₀ x) = 0) →
        stableOrbitalIntegral D C M f.toFun = 0) ∧
    ∀ he : IsElliptic D C γ,
      ∃ (d : I → Fin n → ℂˣ) (j : Fin M.size ≃ Fin n) (k : Fin n → (S).maximalCompact)
        (m : ∀ i : Fin M.size, OrbitalMeasureData (harrisNormOneMeasure D C μ)
          (⟨(k (j i)).val, (S).maximalCompact_le_zeroGroup (k (j i)).property⟩ : (S).zeroGroup)),
        (∀ τ, Function.Injective (d τ)) ∧
        (∀ a τ, pointMatrices D C (k a).val.val τ =
          Matrix.diagonal (harrisDiagonalOrder C (fun τ b => (d τ b : ℂ)) a τ)) ∧
        (∀ a, (S).IsEllipticRegular (k a).val) ∧
        (∀ a, KottwitzReal.IsStablyConjugate D γ
          (scalarPoint σ (scale σ γ) * (k a).val.val)) ∧
        (∀ i, ((m i).centralizer Set.univ).toReal = ((M.compactForm he).measure Set.univ).toReal) ∧
        ∀ (χ : Subgroup.center G →* ℂˣ) (f : KottwitzReal.TestFunction σ χ)
          (f₀ : (R).zeroGroup → ℂ),
          (∀ g : G₁, f₀ (e g) = f.toFun g) →
          stableOrbitalIntegral D C M f.toFun =
            (χ (scalarCentral σ (scale σ γ)) : ℂ) *
              ∑ i, orbitalIntegralOn (m i) (fun x => f₀ x)

end Langlands.RealReductive.Bridge
