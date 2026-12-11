import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum

/-!
# Finite weak approximation for unitary similitudes
-/

namespace Langlands.BaseChange.Unitary

open _root_.Algebra
open Langlands.Shimura

/-- A central simple algebra with a second-kind involution has weak approximation
for its similitude group at every finite set of finite places. -/
def SimilitudeFiniteWeakApproximationStatement : Prop :=
  ∀ (k P A : Type) [Field k] [NumberField k] [Field P] [Algebra k P]
    [IsQuadraticExtension k P] [Ring A] [Algebra k A] [Algebra P A]
    [IsScalarTower k P A] [FiniteDimensional P A] [Algebra.IsCentral P A]
    [IsSimpleRing A] (c : P ≃ₐ[k] P) (s : AlgebraInvolution k A),
    (∃ z, c z ≠ z) →
    (∀ z, s (algebraMap P A z) = algebraMap P A (c z)) →
    ∀ (d : ℕ) (b : Module.Basis (Fin d) k A),
      HasFinitePointWeakApproximation k (globalSimilitudeGroup b s)

end Langlands.BaseChange.Unitary
