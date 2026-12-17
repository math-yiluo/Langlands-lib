import Langlands.Ngo.Local.FixedTorusComponents
import Langlands.Ngo.Local.TameTorusQuotient

/-! # Integral lifts and neutral reduction in a tame splitting field -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w

/-- The kernel condition for the tame torus quotient is equivalent to integral extension
with reduction in the identity component of the inertia-fixed torus. -/
def TameNeutralReductionStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
    {ζ : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L}, IsGenerator c ζ σ →
    ∀ {I : Type w} [Group I] {X : Type u} [AddCommGroup X] [Module.Finite ℤ X]
      (ρ : Representation ℤ I X) (g : I), (∀ i, ∃ j : ℕ, ρ i = ρ g ^ j) →
      ∀ p : tameTorus (ρ g) σ,
        ((∀ x, tameOrder c (p.val x) = 1) ↔
          ∃! q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ,
            (integralUnit K L).comp q = p.val) ∧
        (∀ q, (integralUnit K L).comp q = p.val → (tameResidue c).comp q ∈ fixedDualPoints ρ K) ∧
        (tameNeutral c (ρ g) p.val ↔
          ∃ (q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ)
            (r : fixedDualPoints ρ K), (integralUnit K L).comp q = p.val ∧
              r.val = (tameResidue c).comp q ∧
              fixedTorusSpecPoint ρ r ∈ connectedComponent (fixedTorusSpecPoint ρ (1 : fixedDualPoints ρ K)))

end Langlands.Ngo.Local
