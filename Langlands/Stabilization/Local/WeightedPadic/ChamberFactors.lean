import Langlands.Stabilization.Local.WeightedPadic.ChamberClearing

/-! # Coherent square denominators for chamber scalars -/

noncomputable section
open Classical Polynomial

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral GMFamily

universe v r

/-- A quotient in a single phase with both factors nonvanishing on `S`. -/
def PhaseQuotient {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (S : Set (RealTorus Λ)) (g : Λ) (f : RealTorus Λ → ℂ) : Prop :=
  ∃ p q : ℂ[X], ∀ s ∈ S, p.eval (phase g s) ≠ 0 ∧ q.eval (phase g s) ≠ 0 ∧
    p.eval (phase g s) = q.eval (phase g s) * f s

/-- A Laurent presentation with both factors nonvanishing on the whole real torus. -/
def TorusUnit {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (S : Set (RealTorus Λ)) (f : RealTorus Λ → ℂ) : Prop :=
  ∃ p q : Λ →₀ ℂ, (∀ t, laurent p (fun x => phase x t) ≠ 0 ∧
    laurent q (fun x => phase x t) ≠ 0) ∧ ∀ s ∈ S,
      laurent p (fun x => phase x s) = laurent q (fun x => phase x s) * f s

/-- Choose one polynomial per root. Its phase depends only on the root line,
and the product for a chamber clears the scalar after squaring. -/
def ChamberFactorsStatement : Prop :=
  ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B}, IsRootSet R → IsLeviSpace R a →
    ∀ (base : ↥(parabolics R a)) (e : E ≃ₗ[ℝ] a), FullLattice Λ →
    ∀ (S : Set (RealTorus Λ)) (b : ↥(parabolics R a) → RealTorus Λ → ℂ), Dense S →
    (∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ S, b base s = c) →
    (∀ P, ∃ (k : ℂ) (C : ℝ), k ≠ 0 ∧ ∀ s ∈ S,
      b P s = k * (‖b P s‖ : ℂ) ∧ 1 ≤ C * ‖b P s‖) →
    (∀ (P Q : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a P.val Q.val v →
      ∀ g : Λ, (∀ x : Λ, (∃ c : ℝ, e x.val = c • v) ↔ ∃ n : ℤ, n • g = x) →
      PhaseQuotient S g (fun s => b Q s / b P s)) →
    ∃ (g : B → Λ) (d : B → ℂ[X]),
      (∀ β ∈ R, (∃ c : ℝ, e (g β).val = c • restrictedRoot a β) ∧
        ∀ s ∈ S, (d β).eval (phase (g β) s) ≠ 0) ∧
      ∀ P : ↥(parabolics R a), TorusUnit S (fun s =>
        (∏ β ∈ P.val, (d β).eval (phase (g β) s)) ^ 2 * b P s)

#check PhaseQuotient
#check TorusUnit
#check ChamberFactorsStatement

end Langlands.Stabilization.Local.WeightedPadic
