import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensity
import Langlands.Stabilization.Local.CentreInduction
import Langlands.Representation.Jacquet.Coinvariants

/-! # Normalized Jacquet traces and the leading terms of twisted induction -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- Transpose of the normalized constant term in the given rational chart. -/
def induce (Q : SourceLevi M N) : Dist N →ₗ[ℂ] Dist M :=
  (Q.L.chart.constantTest M.D.ω M.D.continuous).dualMap

/-- Induction from strictly smaller groups of arbitrary covariant distributions. -/
def lower (M : SourceSpace F) : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ (N : SourceSpace F) (Q : SourceLevi M N),
    Lie.dimension N.G < Lie.dimension M.G ∧ AdmissibleCharacter N ∧
    ∃ t : Dist N, (∀ a g, t (Hecke.TestFunction.pullback
      (BaseChange.twistedConjugationHomeomorph (rationalPoints.map N.α.hom) a) g) =
        (N.D.ω a : ℂ) * t g) ∧ x = induce Q t}

/-- The trace on the actual radical coinvariants. The two equations specify the
ordinary normalized Levi action and the operator at the Levi origin. -/
def IsJacquetTrace (Q : SourceLevi M N) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (rationalPoints M.G) V) (A : Module.End ℂ V) (t : Dist N) : Prop :=
  let U := Q.L.chart.U
  let q := Jacquet.mk ρ U
  ∃ (σ : Representation ℂ (rationalPoints N.G) (Jacquet.Coinvariants ρ U))
    (hσ : IsAdmissible σ) (B : Module.End ℂ (Jacquet.Coinvariants ρ U)),
    (∀ m v, σ m (q v) = ((Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ)) •
      q (ρ (Q.L.chart.i m) v)) ∧
    (∀ v, B (q v) = (Q.L.chart.root 1 : ℂ)⁻¹ • q (ρ Q.L.z (A v))) ∧
    t = BaseChange.twistedDistribution N.D.dg σ hσ B

/-- A common test for each Jacquet trace evaluation, with no prescribed level. -/
def Realization : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → ∀ (Q : SourceLevi M N) (g : Tests N),
    ∃ f : Tests M, ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (rationalPoints M.G) V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V),
      (∀ a v, ρ (rationalPoints.mapEquiv M.α a) (A v) = (M.D.ω a : ℂ) • A (ρ a v)) →
      ∀ t, IsJacquetTrace Q ρ A t → BaseChange.twistedDistribution M.D.dg ρ hρ A f = t g

/-- Leading terms of Jacquet restriction to `C` after induction from `D`.
The count depends only on the two charts. Each leading term induces back to
the original distribution, and all the other terms are properly induced. -/
def Mackey : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F},
    AdmissibleCharacter M → ∀ C D : Chart M, Lie.dimension D.N.G ≤ Lie.dimension C.N.G →
    ∃ r : ℕ, (C = D → 0 < r) ∧ (Lie.dimension D.N.G < Lie.dimension C.N.G → r = 0) ∧
    ∀ (S : Series.{u} D) (s : RealTorus D.lattice),
      ∃ t, IsJacquetTrace C.Q (S.action.ρ s) (S.action.origin s) t ∧
      ∃ y : Fin r → Dist C.N,
        (∀ i, y i ∈ tempered.{u} C.N ∧ induce C.Q (y i) = inducingTrace (M := M) S.action s) ∧
        t - ∑ i, y i ∈ lower C.N

/-- Sufficient trace and Jacquet identities for the dimension filtration. -/
def Reduction : Prop :=
  CentreInduction.NormalizedTrace.{u} → FiniteCharts.{u} → IrreducibleSpan.{u} →
    TemperedTraceStatement.{u,0} → TwistedDensityStatement → Realization.{u} → Mackey.{u} →
    GradedJacquetStatement.{u}

#check IsJacquetTrace
#check Realization
#check Mackey
#check Reduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
