import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Localization.FractionRing

/-! # A length bound via an embedding into the torsion dual -/

set_option autoImplicit false

namespace Langlands.DieudonneCovectors.CartierDual

universe u

/-- An abstract linear embedding into the fraction-valued torsion dual over a PID. -/
def TorsionEmbeddingStatement (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    Module.IsTorsion R M →
    ∃ f : M →ₗ[R] (M →ₗ[R] (FractionRing R ⧸ LinearMap.range
      (Algebra.linearMap R (FractionRing R)))), Function.Injective f

end Langlands.DieudonneCovectors.CartierDual
