import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetInputs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Opposite Jacquet spectra on cuspidal tests -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Generation TraceImage.Graded
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- Generalized central eigenvectors with eigenvalues in a given set. -/
def centralSpectrum (N : SourceSpace F) (z : Subgroup.center (rationalPoints N.G))
    (s : Set ℂ) : Submodule ℂ (Dist N) :=
  ⨆ c ∈ s, Module.End.maxGenEigenspace (GroupAction.leftTests z.val).dualMap c

/-- The two source charts have identical embedded Levi and twisting origin. -/
def SameLevi (Q R : SourceLevi M N) : Prop :=
  Q.L.levi ≫ Q.L.incl = R.L.levi ≫ R.L.incl ∧ Q.L.z = R.L.z

/-- On a tempered input, choose a second chart and a central element which
separate the contracting terms of the first Jacquet trace from the entire
second Jacquet trace. The choices are uniform in the representation. -/
def OpposedExponents : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → ∀ (Q : SourceLevi M N),
    Lie.dimension N.G < Lie.dimension M.G →
    ∃ (R : SourceLevi M N) (z : Subgroup.center (rationalPoints N.G)), SameLevi Q R ∧
      ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible →
        (∃ t, IsJacquetTrace Q τ.π.representation τ.A.toLinearMap t ∧
          t ∈ tempered.{u} N ⊔ centralSpectrum N z {c | ‖c‖ < 1}) ∧
        (∃ t, IsJacquetTrace R τ.π.representation τ.A.toLinearMap t ∧
          t ∈ centralSpectrum N z {c | 1 ≤ ‖c‖})

/-- For induction from dimension at most that of the restricting Levi,
changing the restricting parabolic preserves the leading Jacquet trace. -/
def LeadingComparison : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → ∀ (Q R : SourceLevi M N),
    SameLevi Q R → ∀ D : Chart M, Lie.dimension D.N.G ≤ Lie.dimension N.G →
    ∀ (S : Series.{u} D) (s : RealTorus D.lattice), ∃ t v,
      IsJacquetTrace Q (S.action.ρ s) (S.action.origin s) t ∧
      IsJacquetTrace R (S.action.ρ s) (S.action.origin s) v ∧ t - v ∈ lower N

/-- Two restrictions with separated central spectra suffice for the descent
of a tempered functional to a tempered trace on the Levi. -/
def OpposedReduction : Prop :=
  TemperedTraceStatement.{u,0} → TwistedDensityStatement → Mackey.{u} →
    LeadingComparison.{u} → OpposedExponents.{u} → CuspidalSeparationStatement.{u}

#check centralSpectrum
#check SameLevi
#check OpposedExponents
#check LeadingComparison
#check OpposedReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
