import Langlands.Stabilization.Local.WeightedPadic.ChamberClearing

/-! # Removable poles along real root lines -/

noncomputable section

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral

universe v w r t

/-- A bounded continuous Laurent fraction on a dense part of the unitary
height torus has a denominator without unitary zeros if its original
denominator is a product of Laurent polynomials supported on lines. -/
def BoundedRemovalStatement : Prop :=
  ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {A : Type r} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (e : E ≃ₗ[ℝ] A), FullLattice Λ →
  ∀ {V : Type w} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (S : Set (RealTorus Λ)) (f : RealTorus Λ → V),
    Dense S → ContinuousOn f S → (∃ C : ℝ, ∀ s ∈ S, ‖f s‖ ≤ C) →
  ∀ {ι : Type t} (I : Finset ι) (v : ι → A) (q : ι → Λ →₀ ℂ) (p : Λ →₀ V),
    (∀ i ∈ I, q i ≠ 0 ∧ ∀ x ∈ (q i).support, ∃ c : ℝ, e x.val = c • v i) →
    (∀ s ∈ S, laurent p (fun x => phase x s) =
      (∏ i ∈ I, laurent (q i) (fun x => phase x s)) • f s) →
    PoleFreeOn S f

#check BoundedRemovalStatement

end Langlands.Stabilization.Local.WeightedPadic
