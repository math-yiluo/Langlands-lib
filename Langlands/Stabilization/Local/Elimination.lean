import Langlands.Stabilization.Local.TwistInterpolation
import Langlands.Stabilization.Local.EllipticPairing

/-! # Removing restrictions in the p-adic elliptic pairing, MW X.3.4 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.Elimination
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic HarmonicAnalysis
open TwistInterpolation EllipticPairing
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {t : Weighted.LocalTriplet G} (S : Family t)
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage G.α ≃+ Λ} {D : TraceOrbits.{u,0} e}

/-- Traces of the unwanted constant terms are in the span of the
induced traces outside the selection. -/
def outside (B : Selection D) : Prop :=
  ∀ l, ¬ (S.P l).above (S.P S.m) →
    AdmissibleCharacter (S.P l).M ∧
    ∀ τ : TemperedOmega.{u} (S.P l).M, ∃ c : Point D →₀ ℂ,
      (∀ x ∈ c.support, x.1 ∉ B.I) ∧
      ∀ (f : G.tests.Test) (h : SchwartzBruhat (rationalPoints (S.P l).M.G)),
        (∀ y, h y = (S.P l).L.L.chart.constant G.D.ω f y) →
        τ.trace h = ∑ x ∈ c.support, c x * TwistInterpolation.trace D f x.1 x.2

abbrev Index (B : Selection D) := Σ i : ↥B.I, (B.A i).J

def value (B : Selection D) (f : G.tests.Test) (x : Index B) (s : RealTorus Λ) : ℂ :=
  TwistInterpolation.trace D f x.1.val ((B.A x.1).shift x.2 + (D.orbit x.1.val).pull s)

/-- Finite restriction of the trace matrix in X.3.3 (1), at a fixed second test. -/
def matrix (B : Selection D) (σ : Measure (RealTorus Λ))
    (a : Index B → Index B → ℂ) (f g : G.tests.Test) : ℂ :=
  ∫ s, ∑ x, ∑ y, a x y * conj (value B f x s) * value B g y s ∂σ

variable {Z : Type} [TopologicalSpace Z] (q : rationalPoints G.G → Z)

def comparison (D : TraceOrbits.{u,0} e) (σ : Measure (RealTorus Λ)) : Prop :=
  ∀ g : G.tests.Test, S.relative (G.tests.classOf g) →
    ∃ (B : Selection D) (a : Index B → Index B → ℂ),
      B.compatible ∧ B.expansion t q ∧ outside S B ∧
      ∀ f : G.tests.Test, S.left (G.tests.classOf f) (G.tests.classOf g) +
        S.right (G.tests.classOf f) (G.tests.classOf g) = matrix B σ a f g

def Statement : Prop :=
  TemperedTraceStatement.{u,0} → TorusSeparation.Statement.{0} →
  TwistInterpolation.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {Z : Type} [TopologicalSpace Z]
    (q : rationalPoints G.G → Z) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} {e : Weighted.HeightImage G.α ≃+ Λ}
    (D : TraceOrbits.{u,0} e) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    AdmissibleCharacter G → comparison S q D σ →
    (∀ g, S.relative g →
      (∀ f, ∃ h, S.relative h ∧ h ∈ Twisted.tests t q ∧
        S.left f g + S.right f g = S.left h g + S.right h g) ∧
      ((∀ f, S.vanishes f g) ↔ ∀ f, S.relative f → S.vanishes f g) ∧
      ((∀ f, S.vanishes f g) ↔ ∀ f, S.small q f → S.vanishes f g)) ∧
    S.extension q

#check outside
#check comparison
#check Statement

end Langlands.Stabilization.Local.Elimination
