import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.Proper.Basic

/-! # Proper linear realization of a twist from a matrix recurrence -/

noncomputable section
open Topology

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

/-- The target representation is proper even after forgetting the inverse.
The conjugating operator is semisimple in the left regular representation. -/
def TwistLinearizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (σ : G ≃* G)
    (n : ℕ) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (q : Polynomial F),
    Continuous σ → IsClosedEmbedding ρ → q.Monic → q.Separable → q.eval 0 ≠ 0 → q.eval 1 = 0 →
    (∀ g : G, ∑ i ∈ q.support, q.coeff i • (ρ (σ^[i] g)).val = 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ (τ : G →* (Matrix (Fin m) (Fin m) F)ˣ)
      (S : (Matrix (Fin m) (Fin m) F)ˣ),
      IsProperMap (fun g => (τ g).val) ∧
      (Algebra.lmul F (Matrix (Fin m) (Fin m) F) S.val).IsSemisimple ∧
      ∀ g, τ (σ g) = S * τ g * S⁻¹

end Langlands.Endoscopy.Weighted.Unramified
