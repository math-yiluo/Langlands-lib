import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor

/-! # Irreducible constituents of the distinguished Harris restriction -/

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The irreducible admissible unitarizable constituents of an essentially unitarizable
irreducible admissible Harris module separate vectors under restriction to the distinguished
special unitary pair. -/
def HarrisDistinguishedModuleProjectionStatement : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ {I : Type} [Finite I] [DecidableEq I] (d : I)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V),
    (harrisPair n I d).IsGKModule ρ π → IsIrreducibleGKModule ρ π →
    IsAdmissibleGKModule ρ → IsHarrisEssentiallyUnitarizable ρ π →
    ∀ v : V, v ≠ 0 →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
        (ρX : Representation ℂ (specialUnitaryCompact n (n - 1)) X)
        (πX : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X),
        IsSpecialUnitaryGKModule n (n - 1) ρX πX ∧ IsIrreducibleGKModule ρX πX ∧
          IsAdmissibleGKModule ρX ∧ IsSpecialUnitaryUnitarizable n (n - 1) ρX πX ∧
          ∃ T : V →ₗ[ℂ] X, T v ≠ 0 ∧
            (∀ k w, T (ρ (harrisDistinguishedCompact d k) w) = ρX k (T w)) ∧
            ∀ Y w, T (π (harrisDistinguishedLie d Y) w) = πX Y (T w)

end Langlands.Shimura
