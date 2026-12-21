import Langlands.Stabilization.Local.Weighted.CorrectedLimit
import Langlands.Stabilization.Local.Weighted.TwistedCorrection
import Langlands.LocalField.CharZeroPadicRealization

/-! # Comparison for functions with unit values on the absolute roots -/

open Classical Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.CharZeroLocalField Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The family calculation in the lemma of MW II.1.9, pp. 212–213. The ordinary
root interval bound and equality of sums on centralizer rays are inputs. -/
def UnitCorrection : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (B : E → ℚ) (a : Submodule ℝ E) (b : Submodule ℝ a)
    (ρ τ : a → a) (χ : b → I → ℚ),
    let A := residueNormalizedAbsoluteValue F
    let T := restrictedB R B a
    let U := (restrictedRoots a R).erase 0
    let X := (restrictedRoots b (T ∪ U)).erase 0
    let D := offRationalWalls b F T χ
    let D₀ := offRationalWalls b F U χ
    let r := twistedCorrectionB b F T ρ χ
    let r₀ := twistedCorrectionB b F U τ χ
    6 < residueChar F → (∀ α ∈ R, 0 < B α ∧ A (B α : F) = 1) →
    (∀ β ∈ U, ∃ δ ∈ U, ∀ γ ∈ rationalRay U β, ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ γ = n • δ) →
    (∀ α ∈ X, ∀ q : ℚ, 0 < q → (q : ℝ) • α ∈ X → χ ((q : ℝ) • α) = q • χ α) →
    (∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ) →
    (∀ x ∈ T ∪ U, ∀ q : ℚ, 0 < q → (q : ℝ) • x ∈ T ∪ U → A (q : F) = 1) ∧
    (∀ᶠ t in 𝓝 (1 : Torus F I), r t = r₀ t) ∧
    𝓝[D] (1 : Torus F I) = 𝓝[D₀] (1 : Torus F I) ∧
    ∀ (L : Finset a) (J : Torus F I → Submodule ℝ a → ℂ),
      correctedLimit L b D r J = correctedLimit L b D₀ r₀ J

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.UnitCorrection
