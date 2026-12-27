import Langlands.Stabilization.Local.WeightedPadic.RationalWeightedCharacter
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits

/-! # Vanishing when the character is nontrivial on the fixed Levi center -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

/-- The unitary character condition of MW II.1.1. -/
def UnitaryCharacter {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F) : Prop :=
  ∀ g, ‖(X.D.ω g : ℂ)‖ = 1

/-- The excluded central character case of the spectral construction. -/
def CentralVanishingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    UnitaryCharacter X →
    UnitaryCharacter M ∧ (AdmissibleCharacter M → AdmissibleCharacter X) ∧
    (¬ AdmissibleCharacter M →
      Subsingleton (Weighted.sourceChart M).compact.Q ∧
      Subsingleton (Weighted.sourceChart M).almost.Q ∧
      (∀ τ : TemperedOmega.{u} M, τ.trace = 0) ∧
      ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
        (e : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ →
        Subsingleton (traceSpan.{u} M e) ∧
        (∀ τ : TemperedOmega.{u} M, ∀ s, τ.traceAt e s = 0) ∧
        (∀ τ : TemperedOmega.{u} M,
          (∃ R₀ I, SameRestriction L e τ R₀ ∧ Induces L e τ R₀ I) ∧
          ∀ R₀ I, SameRestriction L e τ R₀ → Induces L e τ R₀ I →
            ∀ s, BaseChange.twistedDistribution X.D.dg (I.ρ s) (I.admissible s) (I.origin s) = 0) ∧
        ∀ {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
          {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
          (∀ τ : TemperedOmega.{u} M,
            (∃ R₀ P, SameRestriction C.baseChart e τ R₀ ∧ Induces C.baseChart e τ R₀ P) ∧
            (∃! W, C.IsWeight τ W) ∧
            ∀ W, C.IsWeight τ W → C.WeightLaws τ W ∧
              ∀ R₀ P, SameRestriction C.baseChart e τ R₀ → Induces C.baseChart e τ R₀ P →
                P.weightedCharacter X.D.dg W = 0) ∧
          ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J ↔ J = 0)

end Langlands.Stabilization.Local.WeightedPadic
