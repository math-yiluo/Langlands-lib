import Langlands.Endoscopy.TransferFactor.Toral
import Mathlib.Analysis.Normed.Ring.Ultra

/-! # The second transfer factor for small character differentials -/

namespace Langlands.Endoscopy.Tempered

open TransferFactor

/-- A single radius for continuous χ-data suffices for every rational torus
point whose root values are given by the exponential series at the `a`-data. -/
def SmallRootFactorStatement : Prop :=
  ∀ {F K : Type} [Field F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    {X : Type} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)
    (R : Finset X) (χ : X → Kˣ → ℂˣ), IsChiDatum ρ R χ → IsContinuousChiDatum ρ R χ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : X → Kˣ) (γ : Multiplicative X →* Kˣ),
      IsADatum ρ R a → IsRationalPoint ρ γ →
      (∀ α ∈ R, ‖(a α : K)‖ < ε ∧
        HasSum (fun n : ℕ => (a α : K) ^ n / (n.factorial : K)) (rootValue γ α)) →
      (∀ α ∈ R, ‖rootValue γ α - 1‖ = ‖(a α : K)‖ ∧
        chiValue (χ α) (rootArgument a γ α) = 1) ∧
      ∀ RH : Finset X, deltaII ρ R RH a χ γ = 1

end Langlands.Endoscopy.Tempered
