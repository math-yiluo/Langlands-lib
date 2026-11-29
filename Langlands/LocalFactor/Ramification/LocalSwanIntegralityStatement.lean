import Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite

/-!
# Integrality of the Swan conductor of finite inertia over a local field

Serre, *Local Fields*, VI §2: the Swan conductor of a finite-dimensional complex representation
of the inertia group of a finite extension of local fields is a natural number. This module
states the assertion for every nonarchimedean local field, of either characteristic.
-/

namespace Langlands.Ramification.Local

/-- Serre, *Local Fields*, VI §2, Theorem 1 and Corollary 1′ (pp. 99–101): for a finite
extension `L` of a nonarchimedean local field `K`, with the Library's finite-level structure
`localTopologicalData K L`, the Swan conductor `inertiaSwanConductor` of every
finite-dimensional complex representation of the inertia group of `L/K` is a natural
number. -/
def FiniteInertiaSwanIntegralityStatement.{uK, uL, uV} : Prop :=
  ∀ (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (L : Type uL) [Field L] [Algebra K L] [FiniteDimensional K L]
    (V : Type uV) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (inertia (localTopologicalData K L) K) V),
    ∃ s : ℕ, inertiaSwanConductor (localTopologicalData K L) K ρ = s

end Langlands.Ramification.Local
