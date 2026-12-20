import Langlands.Endoscopy.Weighted.LeviSplitting

/-! # Determinants for successive Levi descent -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily

universe u v

/-- Project away the summand `V` of `W` in the addition map from `U` and `W`.
The two factors account for the projection of `U` and the remaining addition. -/
def RelativeFactorStatement : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V W Z : Submodule ℝ E), V ≤ W → W ≤ Z → U ≤ Z →
    measureFactor U V (U ⊔ V) *
      measureFactor ((U ⊔ V) ⊓ Vᗮ) (W ⊓ Vᗮ) (Z ⊓ Vᗮ) = measureFactor U W Z

namespace LeviSpaces

variable {ι : Type u} [SemilatticeSup ι] [OrderBot ι] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : LeviSpaces ι E)

/-- Relative to `B` instead of the bottom Levi. -/
def dFrom (B H R T : ι) : ℝ :=
  if B ≤ R ∧ B ≤ T ∧ R ≤ H ∧ T ≤ H then
    measureFactor (D.relative R ⊓ (D.relative B)ᗮ) (D.relative T ⊓ (D.relative B)ᗮ)
      (D.relative H ⊓ (D.relative B)ᗮ)
  else 0

/-- Restriction of a family of deformation coefficients to a Levi `L`
inside `R`, written via descent to the original starting Levi. -/
def inducedCoefficient [Fintype ι] (L R : ι) (c : ι → ℂ) : ℂ :=
  ∑ B, (D.d R L B : ℂ) * c B

end LeviSpaces

/-- Nonzero paths through `R` have `R = L ⊔ B`, with equality of the two
measure factors including all cases of zero coefficients. -/
def SuccessiveFactorsStatement : Prop :=
  ∀ (ι : Type u) [SemilatticeSup ι] [OrderBot ι] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E), (∀ A B, D.flat (A ⊔ B) = D.flat A ⊓ D.flat B) →
    (∀ H L T, D.dFrom ⊥ H L T = D.d H L T) ∧
    ∀ H L B T R, D.d R L B * D.dFrom B H R T =
      if B ≤ T ∧ R = L ⊔ B then D.d H L T else 0

/-- Regroup the deformation after applying equisingular descent on each
contributing intermediate pair. Only rows with nonzero coefficients enter. -/
def DescentSumStatement : Prop :=
  ∀ (ι : Type u) [SemilatticeSup ι] [OrderBot ι] [Fintype ι] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E), (∀ A B, D.flat (A ⊔ B) = D.flat A ⊓ D.flat B) →
    ∀ (H L : ι) (c f : ι → ℂ) (J : ι → ι → ℂ),
    (∀ R B, R ≤ H → D.d R L B ≠ 0 → f R = ∑ T, (D.dFrom B H R T : ℂ) * J B T) →
      (∑ R with R ≤ H, D.inducedCoefficient L R c * f R) =
        ∑ T, (D.d H L T : ℂ) * ∑ B with B ≤ T, c B * J B T

def LeviRegroupingStatement : Prop :=
  RelativeFactorStatement.{v} ∧ SuccessiveFactorsStatement.{u,v} ∧ DescentSumStatement.{u,v}

end Langlands.Endoscopy.Weighted
