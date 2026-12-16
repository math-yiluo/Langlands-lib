import Langlands.Ngo.Counting.OrbitalMass
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transporting an orbital model across an isomorphism of rational groups -/

namespace Langlands.Ngo.Counting

open MeasureTheory MulAction QuotientIntegration

universe u v w t r s

/-- A topological isomorphism matching the stabilizers, integral subgroups and
unit conditions transports the model with the same volume factor. -/
def ModelTransportStatement : Prop :=
  ∀ (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [MeasurableSpace F] [BorelSpace F] (X : Type v) [MulAction F X]
    (x : X) (K : Subgroup F) (U : Set X)
    (G : Type w) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (Y : Type t) [MulAction G Y]
    (y : Y) (L : Subgroup G) (V : Set Y) (e : F ≃ₜ* G),
    (∀ a, e a ∈ stabilizer G y ↔ a ∈ stabilizer F x) →
    (∀ a, e a ∈ L ↔ a ∈ K) →
    (∀ a, (e a)⁻¹ • y ∈ V ↔ a⁻¹ • x ∈ U) →
    let H := stabilizer F x
    let J := stabilizer G y
    ∃ q : LeftQuotient H ≃ₜ LeftQuotient J,
      (∀ a, q (Quotient.mk _ a) = Quotient.mk _ (e a)) ∧
      ∀ [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
        (dg : Measure F) (ν : Measure (LeftQuotient H)) (c : ℝ)
        (P : Type r) [Group P] (M : Type s) [MulAction P M]
        (σ : P ≃* P) (τ : M ≃ M) (p : P),
        IsOrbitalModel σ τ p x K U dg c ν ↔
        IsOrbitalModel σ τ p y L V (Measure.map e dg) c (Measure.map q ν)

end Langlands.Ngo.Counting
