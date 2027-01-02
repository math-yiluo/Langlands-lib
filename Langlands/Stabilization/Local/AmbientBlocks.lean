import Langlands.Stabilization.Local.EllipticAverage
import Langlands.Stabilization.Local.CentralPeriods
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits

/-! # Separating the ambient central characters in MW X.3.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.AmbientBlocks
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open EllipticPairing EllipticMatrix EllipticAverage
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {t : Weighted.LocalTriplet G} {S : Family t}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage G.α ≃+ Λ)

def vector (B : Block.{u} S) (i : B.J) (s : RealTorus Λ) : traceSpan.{u} G e :=
  ∑ k, B.c i k • traceVector e (B.τ i k) s

/-- Stability of the span of the basis at the chosen central character. -/
def stable (B : Block.{u} S) : Prop :=
  ∀ k : RealTorus Λ, (∀ z, phase (height S e z) k = 1) →
    ∀ i, vector e B i k ∈ Submodule.span ℂ (Set.range fun j => vector e B j 0)

variable (σ : Measure (RealTorus Λ))

def term (B : Block.{u} S) (f g : Test G) : ℂ :=
  ∫ s, integrand e B f g s ∂σ

variable {I : Type} (B : I → Block.{u} S)

def total (f g : Test G) : ℂ := ∑' i, term e σ (B i) f g

/-- Distinct representatives are distinguished on the kernel of height. -/
def distinct : Prop :=
  ∀ i j, i ≠ j → ∃ z, height S e z = 0 ∧ ((B i).χ z : ℂ) ≠ ((B j).χ z : ℂ)

def Statement : Prop :=
  CentreHeights.Statement → CentralPeriods.Statement → EllipticMatrix.Statement.{u} →
  EllipticAverage.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (e : Weighted.HeightImage G.α ≃+ Λ),
    FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      {I : Type} (B : I → Block.{u} S) (U : Set (Test G)),
    (∀ f ∈ U, S.cusp (G.tests.classOf f)) →
    (∀ f ∈ U, ∀ z, Hecke.TestFunction.leftTranslate (rationalPoints.map S.A.i z) f ∈ U) →
    (∀ l, IsIso ((S.P l).L.L.levi ≫ (S.P l).L.L.incl) →
      ∀ f ∈ U, ∀ x, (S.P l).diff (G.tests.classOf f) x = 0) →
    distinct e B → (∀ i, stable e (B i)) → (∀ i, separates e (B i) U) →
    (∀ f ∈ U, ∀ g ∈ U, (Function.support fun i => term e σ (B i) f g).Finite) →
    (∀ f ∈ U, ∀ g ∈ U, total e σ B f g =
      S.left (G.tests.classOf f) (G.tests.classOf g) +
      S.right (G.tests.classOf f) (G.tests.classOf g)) →
    (∀ i, ∃ T : Twists e (B i), ∀ p q, (average T).a p q = 0) ∧
    (∀ i f g, term e σ (B i) f g = 0) ∧ ∀ f g, total e σ B f g = 0

#check stable
#check distinct
#check Statement

end Langlands.Stabilization.Local.AmbientBlocks
