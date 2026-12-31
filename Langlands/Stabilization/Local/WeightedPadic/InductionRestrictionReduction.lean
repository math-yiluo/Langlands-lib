import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent

/-! # Reduction of restriction along induction to preservation of tempered pairs -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- It suffices that normalized induction of a tempered twisted pair has finite
length, has an invariant positive form preserved by the twisted operator, and
has tempered constituents. -/
def InductionRestrictionReduction : Prop :=
  (∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → ∀ (Q : SourceLevi M N)
      {E : Type} [AddCommGroup E] [Module ℝ E] {Γ : AddSubgroup E}
      (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ →
    ∀ (τ : TemperedOmega.{u} N) R P, SameRestriction Q d τ R → Induces Q d τ R P →
    ∀ s, (SmoothRep.of (P.ρ s) (P.admissible s).1).HasFiniteLength ∧
      (∃ b : InvariantPositiveForm (P.ρ s), ∀ v w, b.inner (P.origin s v) (P.origin s w) =
        b.inner v w) ∧ TemperedConstituents M (SmoothRep.of (P.ρ s) (P.admissible s).1)) →
  InductionRestrictionStatement.{u}

#check InductionRestrictionReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
