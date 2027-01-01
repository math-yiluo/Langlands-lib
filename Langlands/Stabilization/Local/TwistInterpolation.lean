import Langlands.Stabilization.Local.TorusSeparation
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.Stabilization.Local.TwistedExceptional

/-! # Interpolating traces away from the exceptional classes, MW X.3.4 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.TwistInterpolation
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage G.α ≃+ Λ}

/-- The chosen inducing families, with the ambient twist translates on each. -/
structure Selection (D : TraceOrbits.{u,0} e) where
  I : Finset D.T
  proper : ∀ i : ↥I, ¬ IsIso ((D.source i.val).Q.L.levi ≫ (D.source i.val).Q.L.incl)
  A : ∀ i : ↥I, TorusSeparation.Translates (D.orbit i.val)
  σ : ∀ i : ↥I, Measure (RealTorus (D.orbit i.val).lattice)
  haar : ∀ i, (σ i).IsAddHaarMeasure
  prob : ∀ i, IsProbabilityMeasure (σ i)

variable {D : TraceOrbits.{u,0} e}

abbrev Point (D : TraceOrbits.{u,0} e) := Σ j, RealTorus (D.orbit j).lattice

def vector (x : Point D) : traceSpan.{u} G e := (D.orbit x.1).induce x.2

def trace (D : TraceOrbits.{u,0} e) (f : G.tests.Test) (j : D.T)
    (ν : RealTorus (D.orbit j).lattice) : ℂ := ((D.orbit j).induce ν).val f

namespace Selection
variable (B : Selection D)

def supported (f : G.tests.Test) : Prop := ∀ j ∉ B.I, ∀ ν, trace D f j ν = 0

def agrees (f h : G.tests.Test) : Prop :=
  ∀ i : ↥B.I, ∀ j s, let ν := (B.A i).shift j + (D.orbit i.val).pull s
                     trace D h i.val ν = trace D f i.val ν

def multiplier (b : ∀ i : ↥B.I, RealTorus (D.orbit i.val).lattice → ℂ)
    (f : G.tests.Test) (x : Point D) : ℂ :=
  if h : x.1 ∈ B.I then b ⟨x.1, h⟩ x.2 * trace D f x.1 x.2 else 0

/-- A condition on finite relations among virtual traces modulo the subspace
invisible at one compact open level. -/
def compatible : Prop :=
  ∀ f : G.tests.Test, ∃ H : CompactOpenSubgroup (rationalPoints G.G),
    ∀ b : ∀ i : ↥B.I, RealTorus (D.orbit i.val).lattice → ℂ,
    (∀ i k ν w (π : (B.A i).J ≃ (B.A k).J),
       (∀ j, (B.A i).character j ν = (B.A k).character (π j) w) → b i ν = b k w) →
    ∀ c : Point D →₀ ℂ,
      Finsupp.linearCombination ℂ vector c ∈ withoutFixed e H →
      Finsupp.linearCombination ℂ (B.multiplier b f) c = 0

def regular : Prop :=
  ∀ (f : G.tests.Test) (i : ↥B.I), trace D f i.val ∈ phaseSpan (D.orbit i.val).lattice

/-- The full-torus expansion is needed only on tests supported on the selection. -/
def expansion (t : Weighted.LocalTriplet G) {Z : Type} [TopologicalSpace Z]
    (q : rationalPoints G.G → Z) : Prop :=
  ∀ δ ∈ (Twisted.tests t q).dualAnnihilator,
    ∃ c : ∀ i : ↥B.I, RealTorus (D.orbit i.val).lattice → ℂ,
      (∀ i, Integrable (c i) (B.σ i)) ∧
      ∀ f : G.tests.Test, B.supported f → δ (G.tests.classOf f) =
        ∑ i : ↥B.I, ∫ ν, trace D f i.val ν * c i ν ∂B.σ i

end Selection

def Statement : Prop :=
  TorusSeparation.Statement.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    (t : Weighted.LocalTriplet G) {Z : Type} [TopologicalSpace Z] (q : rationalPoints G.G → Z)
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage G.α ≃+ Λ} {D : TraceOrbits.{u,0} e} (B : Selection D),
    B.regular → B.compatible → B.expansion t q →
    ∀ f : G.tests.Test, ∃ h : G.tests.Test,
      G.tests.classOf h ∈ Twisted.tests t q ∧ B.supported h ∧ B.agrees f h

#check Selection.compatible
#check Selection.expansion
#check Statement

end Langlands.Stabilization.Local.TwistInterpolation
