import Langlands.Stabilization.Local.Weighted.CorrectedLimit
import Langlands.Stabilization.Local.Weighted.TwistedCorrectionStatement

/-! # The invariant limit with a system of functions on centralizers -/

open Classical Filter Topology Langlands.GMFamily Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The comparison step of MW II.1.9(4)–(6), with the product formula on Levis
and the ordinary estimate II.1.7(12) as inputs. The exponent `s` is preserved. -/
def CorrectedLimitComparison : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (T U : Finset E) (ρ τ : E → E) (χ : a → I → ℚ)
    (w : Torus F I → Submodule ℝ E → Submodule ℝ E → ℂ)
    (J : Torus F I → Submodule ℝ E → ℂ) (J₀ : Submodule ℝ E → ℂ) (d : Torus F I → ℝ) (s : ℝ),
    let X := (restrictedRoots a (T ∪ U)).erase 0
    let D := offRationalWalls a F (T ∪ U) χ
    let l := 𝓝[D] (1 : Torus F I)
    let r := twistedCorrectionB a F T ρ χ
    let c := twistedComparison a F T U ρ τ χ
    let c₁ := twistedComparisonAtOne a F T U ρ τ χ
    (∀ α ∈ X, χ α ≠ 0) →
    (∀ α ∈ X, ∀ q : ℚ, 0 < q → (q : ℝ) • α ∈ X → χ ((q : ℝ) • α) = q • χ α) →
    (∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ) →
    (∀ᶠ t in l, ∀ L ∈ leviSpaces R a, leviCorrection R a L (r t) =
      ∑ K ∈ leviSpaces R a with L ≤ K, leviCorrection R a K (c t) * w t K L) →
    0 < s → Tendsto d l (𝓝 0) → (∀ᶠ t in l, 0 ≤ d t) →
    (∀ K ∈ leviSpaces R a, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l,
      ‖J₀ K - inducedSum R a w J t K‖ ≤ C * d t ^ s) →
    let y := inducedComparison R a c₁ J₀
    l.NeBot ∧ Tendsto (correctedSum R a r J) l (𝓝 y) ∧
      correctedLimit R a D r J = y ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l,
        ‖y - correctedSum R a r J t‖ ≤ C * d t ^ s

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectedLimitComparison
