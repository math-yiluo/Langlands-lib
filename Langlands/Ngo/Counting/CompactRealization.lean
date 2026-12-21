import Langlands.Ngo.Counting.CoverDescent

/-! # Joint compact support and finite étale realization for finite type schemes -/

namespace Langlands.Ngo.Counting

universe u

/-- A single extension of geometric compact supports to all finite type schemes
with equivariant localization, also natural for finite étale surjections. -/
def CompactRealizationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)],
    ∃ E : CompactExtension ℓ k, E.AgreesOnSeparated ∧ E.HasLocalization ∧
      ∃ T : E.EtalePullback, T.AgreesOnSeparated ∧ T.HasLocalization

end Langlands.Ngo.Counting
