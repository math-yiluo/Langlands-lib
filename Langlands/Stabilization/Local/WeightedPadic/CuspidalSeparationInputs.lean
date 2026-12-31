import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent

/-! # Finite-length traces and the cuspidal annihilator -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- Virtual admissible finite-length traces with the prescribed intertwining law. -/
def finiteTraces : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))
    (hπ : π.IsAdmissible) (A : Module.End ℂ π), π.HasFiniteLength ∧
    (∀ g v, π.representation (rationalPoints.mapEquiv M.α g) (A v) =
      (M.D.ω g : ℂ) • A (π.representation g v)) ∧
    x = BaseChange.twistedDistribution M.D.dg π.representation hπ A}

/-- The span of transposes of proper constant terms on finite-length traces. -/
def finiteProper : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ (N : SourceSpace F) (Q : SourceLevi M N),
    Lie.dimension N.G < Lie.dimension M.G ∧ AdmissibleCharacter N ∧
    ∃ t ∈ finiteTraces.{u} N, x = t.comp (Q.L.chart.constantTest M.D.ω M.D.continuous)}

/-- Stability of the full test annihilator at every step of the dimension filtration. -/
def Stability : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ n (f : Tests M), Kills f (below.{u} M n) →
    (∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Γ), FullLattice Γ →
      ∀ b, Kills (multiply e b f) (below.{u} M n)) ∧
    ∀ z ∈ Subgroup.center (rationalPoints M.G),
      Kills (GroupAction.leftTests z f) (below.{u} M n)

/-- The graded lifts with the actual constant terms and finite-length pullback. -/
def FiniteLifts : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ n < Lie.dimension M.G,
    ∃ (k : ℕ) (N : Fin k → SourceSpace F) (Q : ∀ i, SourceLevi M (N i))
      (L : ∀ i, Tests (N i) →ₗ[ℂ] Tests M),
    let I := fun i => ((Q i).L.chart.constantTest M.D.ω M.D.continuous).dualMap
    (∀ i, AdmissibleCharacter (N i) ∧ Lie.dimension (N i).G = n ∧
      IsInduction.{u} (Q i) (I i) ∧
      ∀ x ∈ finiteTraces.{u} M, x.comp (L i) ∈ finiteTraces.{u} (N i)) ∧
    ∀ x ∈ below.{u} M (n + 1), ∃ y : ∀ i, Dist (N i),
      (∀ i, y i ∈ tempered.{u} (N i)) ∧ x - ∑ i, I i (y i) ∈ below.{u} M n ∧
      ∀ i g, Kills g (proper.{u} (N i)) → x (L i g) = y i g

/-- Finite-length character transfer through the transpose of the constant term. -/
def FiniteInduction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → finiteProper.{u} M ≤ finiteTraces.{u} M

/-- On the tempered spectrum, arbitrary proper finite-length induction contributes
only the span of proper inductions of irreducible tempered data. -/
def TemperedIntersection : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M →
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Γ), FullLattice Γ →
    traceSpan.{u} M e ⊓ finiteProper.{u} M ≤ proper.{u} M

/-- Descent of the finite-length annihilator and separation on its tempered part. -/
def Reduction : Prop :=
  FiniteLifts.{u} → InductionRestrictionStatement.{u} → FiniteInduction.{u} →
    TemperedIntersection.{u} → CuspidalSeparationStatement.{u}

#check finiteTraces
#check finiteProper
#check Stability
#check FiniteLifts
#check FiniteInduction
#check TemperedIntersection
#check Reduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
