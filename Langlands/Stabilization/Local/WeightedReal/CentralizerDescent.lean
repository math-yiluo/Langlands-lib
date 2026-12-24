import Langlands.Stabilization.Local.WeightedReal.CentralizerGerm
import Langlands.Stabilization.Local.Weighted.ScaledRhoDescentStatement

/-! # Induced centralizer coefficients at projected real heights -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

/-- Ordinary descent and ray sums in the integral selections of II.1.8(7)–(10). -/
def OrdinarySelections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (T : Finset E) (ρ : E → E) (τ : A → A) : Prop :=
  ∀ α ∈ (restrictedRoots A T).erase 0,
    let S := T.filter fun β => ∃ n : ℤ, restrictedRoot A β = n • α
    let S' := (restrictedRoots A S).erase 0
    ∃ (U : Finset E) (σ : E → E) (σ' : A → A),
      let U' := (restrictedRoots A U).erase 0
      EqualRaySums S U ρ σ ∧ EqualRaySums S' U' τ σ' ∧
      ∀ δ ∈ U', σ' δ = projectedRho A U σ δ

/-- Distinct nonzero restrictions, included back into the common Euclidean space. -/
def rootsThrough {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (T : Finset E) : Finset E :=
  ((restrictedRoots A T).erase 0).image A.subtype

/-- Evaluate the induced vectors on the included roots. -/
def vectorThrough {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (τ : A → A) (δ : E) : E :=
  (τ (restrictedRoot A δ)).val

/-- The coefficient identity in MW V.6.2(3) from the ordinary comparisons
in the centralizer. The product identity holds for arbitrary bases. -/
def CentralizerDescentStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Submodule ℝ E) (T : Finset E) (ρ : E → E) (τ : A → A) : Prop :=
  OrdinarySelections A T ρ τ →
  (∀ δ ∈ (restrictedRoots A T).erase 0, τ δ = projectedRho A T ρ δ) ∧
  ∀ L : Submodule ℝ E, L ≤ A →
    let U := rootsThrough A T
    let σ := vectorThrough A τ
    (restrictedRoots L U).erase 0 = (restrictedRoots L T).erase 0 ∧
    (∀ β : L, β ≠ 0 → projectedRho L U σ β = projectedRho L T ρ β) ∧
    (∀ b : L → ℝ, centralizerProduct L U σ b = centralizerProduct L T ρ b) ∧
    ∀ (R : Finset E) (a K : Submodule ℝ E),
      centralizerLeviValue R a L K U σ = centralizerLeviValue R a L K T ρ

#check CentralizerDescentStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
