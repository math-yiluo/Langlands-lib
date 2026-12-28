import Langlands.Stabilization.Local.Archimedean.GammaOneLeading

/-! # Continuing the elliptic spectral identity of MW IX.7.3 -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Archimedean

/-- The imaginary parameters contain the real parts of enough complex lines.
This holds when the range is a real form of the complex parameter space. -/
def AxisLines {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (axis : E → V) : Prop :=
  ∀ z : V, ∃ x y : V, z = x + Complex.I • y ∧ ∀ t : ℝ, x + (t : ℂ) • y ∈ Set.range axis

/-- Continue equality of a holomorphic function off finitely many exceptional
hyperplanes with a sum of products of shifted Γ₁ factors with entire coefficients.
Only the values on the axis are compared as input. -/
def GammaContinuationStatement : Prop :=
  GammaOneStatement →
  ∀ {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (axis : E → V),
    AxisLines axis → ∀ {J : Type*} (s : Finset J) (B : J → Finset (GammaMonomial V))
    (c : J → GammaMonomial V → ℂ) (e : J → V → ℂ) (H : GammaMonomial V) (F : V → ℂ),
    (∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ F z) →
    (∀ j z, AnalyticAt ℂ (e j) z) →
    (∀ t, F (axis t) = ∑ j ∈ s, e j (axis t) *
      ∑ b ∈ B j, c j b * gammaOneProduct b (axis t)) →
    ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) →
      (∀ j ∈ s, ∀ b ∈ B j, ∀ a ∈ b, ∀ k : ℤ, k ≠ 0 → a.1 z + a.2 ≠ k) →
      F z = ∑ j ∈ s, e j z * ∑ b ∈ B j, c j b * gammaOneProduct b z

end Langlands.Stabilization.Local.Archimedean
