import Langlands.Stabilization.Local.AmbientBlocks
import Langlands.Stabilization.Local.Elimination
import Langlands.Stabilization.Local.CentreInduction

/-! # Passage from the constant terms in X.3.3 to interpolation in X.3.4 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.ProperBlocks
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open EllipticPairing EllipticMatrix TwistInterpolation Elimination
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {t : Weighted.LocalTriplet G} (S : Family t)
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage G.α ≃+ Λ} {D : TraceOrbits.{u,0} e}

/-- The tests whose central translates have zero proper constant terms. -/
def cuspidal : Set (Test G) :=
  {f | ∀ z : rationalPoints S.A.A.toGrp, ∀ {M : SourceSpace F} (L : SourceLevi G M),
    ¬ IsIso (L.L.levi ≫ L.L.incl) → L.constant S.laws (G.tests.classOf
      (Hecke.TestFunction.leftTranslate (rationalPoints.map S.A.i z) f)) = 0}

variable (A : Selection D)

/-- A virtual trace on the inducing Levi evaluated on the normalized constant term. -/
def leviTrace (f : Test G) (x : Index A) (s : RealTorus Λ) : ℂ :=
  let R := D.source x.1.val
  let ν := (A.A x.1).shift x.2 + (D.orbit x.1.val).pull s
  ∑ k, R.c k * (R.τ k).traceAt R.d ν (R.Q.L.chart.constantTest G.D.ω G.D.continuous f)

def pairing (σ : Measure (RealTorus Λ)) (a : Index A → Index A → ℂ) (f g : Test G) : ℂ :=
  ∫ s, ∑ x, ∑ y, a x y * conj (leviTrace A f x s) * leviTrace A g y s ∂σ

/-- The two inducing charts coupled by a nonzero coefficient have the same
ambient height of their origins. -/
def aligned (a : Index A → Index A → ℂ) : Prop :=
  ∀ x y, a x y ≠ 0 →
    (Weighted.twistedHeight G.α).height (D.source x.1.val).Q.L.z =
      (Weighted.twistedHeight G.α).height (D.source y.1.val).Q.L.z

variable {Z : Type} [TopologicalSpace Z] (q : rationalPoints G.G → Z)

/-- The finite restriction for a fixed relatively cuspidal second argument.
The ambient blocks stay the same for all tests. -/
def expansion (D : TraceOrbits.{u,0} e) (σ : Measure (RealTorus Λ))
    {I : Type} (B : I → Block.{u} S) : Prop :=
  ∀ g : Test G, S.relative (G.tests.classOf g) →
    ∃ (A : Selection D) (a : Index A → Index A → ℂ),
      A.compatible ∧ A.expansion t q ∧ outside S A ∧ aligned A a ∧
      ∀ f : Test G, S.left (G.tests.classOf f) (G.tests.classOf g) +
        S.right (G.tests.classOf f) (G.tests.classOf g) =
          pairing A σ a f g + AmbientBlocks.total e σ B f g

def Statement : Prop :=
  CentreInduction.NormalizedTrace.{u} → TemperedTraceStatement.{u,0} →
  CentreHeights.Statement → CentralPeriods.Statement → EllipticMatrix.Statement.{u} →
  EllipticAverage.Statement.{u} → AmbientBlocks.Statement.{u} →
  TorusSeparation.Statement.{0} → TwistInterpolation.Statement.{u} → Elimination.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {Z : Type} [TopologicalSpace Z]
    (q : rationalPoints G.G → Z) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} {e : Weighted.HeightImage G.α ≃+ Λ}
    (D : TraceOrbits.{u,0} e) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] {I : Type} (B : I → Block.{u} S),
    FullLattice Λ → AdmissibleCharacter G →
    (∀ l, IsIso ((S.P l).L.L.levi ≫ (S.P l).L.L.incl) →
      ∀ f ∈ cuspidal S, ∀ x, (S.P l).diff (G.tests.classOf f) x = 0) →
    AmbientBlocks.distinct e B → (∀ i, AmbientBlocks.stable e (B i)) →
    (∀ i, separates e (B i) (cuspidal S)) →
    (∀ f g, (Function.support fun i => AmbientBlocks.term e σ (B i) f g).Finite) →
    expansion S q D σ B →
    (∀ i f g, AmbientBlocks.term e σ (B i) f g = 0) ∧
      comparison S q D σ ∧ S.extension q

#check leviTrace
#check expansion
#check Statement

end Langlands.Stabilization.Local.ProperBlocks
