import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound
import Langlands.Stabilization.Local.Archimedean.DiscriminantBound

/-! # Bounded derivatives of the defect on a torus chart (IX.8.2) -/

noncomputable section
open Metric
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean

universe z t

/-- Real hyperplanes cutting out a smaller open set of regular points.
The comparison of products is only required on the closed unit ball. -/
structure RegularCut {n : ℕ} (reg : Set (EuclideanSpace ℝ (Fin n)))
    (R : Finset (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℂ)) where
  k : ℕ
  l : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin n))
  nonzero : ∀ i, l i ≠ 0
  regular : ∀ x ∈ ball 0 2, (∀ i, l i x ≠ 0) → x ∈ reg
  compare : ∀ x ∈ closedBall 0 1, ∏ i, |l i x| ≤ rootDiscriminant R x

/-- IX.8.2, from (5) and (6) to boundedness on the strongly regular locus.
The operator identities are needed only on the larger open chart. -/
def DefectDerivativeBoundStatement : Prop :=
  ∀ {n : ℕ} {Z : Type z} {F : Type t}
    (reg : Set (EuclideanSpace ℝ (Fin n))), IsOpen reg →
    ∀ (R : Finset (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℂ)), RegularCut reg R →
    ∀ (hc : Z → MvPolynomial (Fin n) ℂ) {m : ℕ} (U : Fin m → MvPolynomial (Fin n) ℂ),
    (∀ D, ∃ zs : Fin m → Z, D = ∑ i, U i * hc (zs i)) →
    ∀ (act : Z → F → F) (φ : F → EuclideanSpace ℝ (Fin n) → ℂ),
    (∀ f, ContDiffOn ℝ ∞ (φ f) (ball 0 2 ∩ reg)) →
    (∀ z f, Set.EqOn (φ (act z f)) (constantCoefficientOperator (hc z) (φ f))
      (ball 0 2 ∩ reg)) →
    (∀ D, ∃ N : ℕ, ∀ f, IsBoundedWithExponent (closedBall 0 1) reg R N
      (constantCoefficientOperator D (φ f))) →
    ∀ D f, ∃ c : ℝ, ∀ x ∈ ball 0 1 ∩ reg, ‖constantCoefficientOperator D (φ f) x‖ ≤ c

end Langlands.Stabilization.Local.Archimedean
