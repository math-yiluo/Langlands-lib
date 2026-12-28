import Langlands.Stabilization.Local.Weighted.TwistedCorrection
import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.GermInduction

/-! # Determinant descent and specialization for the scaled root product -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted

open GMFamily Endoscopy.Weighted

universe v

/-- Scaled restrictions lie on positive rational rays through ambient restrictions. -/
def SupportedRays {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (T : Finset E) : Prop :=
  ∀ β ∈ T, restrictedRoot a β ≠ 0 → ∃ q : ℚ, 0 < q ∧
    restrictedRoot a ((q : ℝ) • β) ∈ restrictedRoots a R

/-- Descent for the system variant of II.1.7 and the projection calculation
at a matching pair of root bases. -/
def ScaledCorrectionLaws : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [Fintype Λ]
    (D : GermLeviInterval Λ E Unit) (R : Finset E),
    let a := D.space ⊤
    IsRootSet R → IsLeviSpace R a → (∀ k, IsLeviSpace R (D.space k)) →
    (∀ L ∈ leviSpaces R a, ∃ k, D.space k = L) →
    ∀ (T : Finset E) (ρ : E → E) (u : a → ℝ),
    SupportedRays R a T → (∀ β ∈ T, ∃ s : ℝ, ρ β = s • β) →
    let f := centralizerProduct a T ρ u
    ∀ m r, r ≤ m →
    let b := D.space m
    let V := R.filter fun β => restrictedRoot (D.space r) β = 0
    let w := familyZeroValue V b (inducedFamily V b a f)
    (∑ k, D.coeff false r ⊤ m k * leviCorrection R a (D.space k) f) = w ∧
    ∀ (c : Submodule ℝ E) (τ : E → E) (v : b → ℝ), b ≤ c →
    (∀ α ∈ (restrictedRoots c T).erase 0, τ α.val = (projectedRho c T ρ α : E)) →
    (∀ β ∈ T, restrictedRoot b β ≠ 0 → u (restrictedRoot a β) = v (restrictedRoot b β)) →
    let U := ((restrictedRoots c T).erase 0).image (fun α : c => (α : E))
    let g := centralizerProduct b U τ v
    (∀ Q ∈ parabolics V b, ∀ P ∈ parabolics V a, Q ⊆ P →
      ∀ ξ : StrongDual ℝ b, f P (extendParam b a ξ) = g Q ξ) ∧
      w = leviCorrection R b (D.space r) g

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SupportedRays
#check Langlands.Stabilization.Local.Weighted.ScaledCorrectionLaws
