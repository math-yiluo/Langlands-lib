import Langlands.Representation.Archimedean.SpecialLinearCasimir
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-! # The relative coboundaries for equal Casimirs on the special unitary pair -/

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The zero differential of Vogan–Zuckerman, Proposition 5.4(c), in the form
that the relative coboundary submodule is zero. The two coefficient factors
have the same scalar action of the trace-normalized Casimir. -/
def SpecialUnitaryEqualCasimirCoboundariesStatement : Prop :=
  ∀ (n p : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (specialUnitaryCompact n p) V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsSpecialUnitaryUnitarizable n p ρ π →
    ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F),
      IsIrreducibleLieRepresentation σ →
      ∀ (c : ℂ), slCasimir π = c • LinearMap.id → slCasimir σ = c • LinearMap.id →
      ∀ (q : ℕ),
        relativeCoboundaries (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) q = ⊥

end Langlands.Archimedean
