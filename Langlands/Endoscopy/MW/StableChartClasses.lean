import Langlands.Endoscopy.GeometricTransfer.ArchStableOrbits

/-! # Stable classes and rational orbits in a twisted chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer GeometricTransfer
universe u

/-- The (st1) relation gives the stable classes of geometric transfer on the
semisimple locus. Over a local field they have finite rational transversals. -/
def StableChartClassesStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ θ : G ≅ G,
    Equivalence (StableInChart θ) ∧
    (∀ p q, (rationalTwist θ).IsConjugate ⊤ p q → StableInChart θ p q) ∧
    (∀ p q, StableInChart θ p q → geometricConjugate θ p q ∧
      (TwistedSemisimple θ p ↔ TwistedSemisimple θ q) ∧
      (Nonempty (RegularModel θ p) ↔ Nonempty (RegularModel θ q))) ∧
    ∀ p, TwistedSemisimple θ p →
      (∀ q, StableInChart θ p q ↔ stableClassInChart θ p = stableClassInChart θ q) ∧
      (((∃ (v : ValuativeRel F) (t : TopologicalSpace F),
          @IsNonarchimedeanLocalField F _ v t) ∨ Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) →
        ∃ R : Set (rationalPoints G), R.Finite ∧ R ⊆ stableClassInChart θ p ∧
          ∀ q ∈ stableClassInChart θ p, ∃! r, r ∈ R ∧ (rationalTwist θ).IsConjugate ⊤ r q)

end Langlands.Endoscopy.MW
