import Langlands.Stabilization.Local.EllipticMatrix

/-! # Averaging the ambient matrix over the twists preserving its central character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.EllipticAverage
open GroupScheme Endoscopy.SimultaneousTransfer Spectral EllipticPairing EllipticMatrix
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {t : Weighted.LocalTriplet G} {S : Family t}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage G.α ≃+ Λ) (B : Block.{u} S)

/-- Matrices of twists preserving the fixed central character in the given trace basis. -/
structure Twists where
  K : AddSubgroup (RealTorus Λ)
  [fin : Fintype K]
  periods : ∀ k, k ∈ K ↔ ∀ z, phase (height S e z) k = 1
  m : K → B.J → B.J → ℂ
  acts : ∀ (k : K) i (s : RealTorus Λ) (f : Test G),
    tr e B i (k.val + s) f = ∑ j, m k i j * tr e B j s f

attribute [instance] Twists.fin

variable {e B}

def average (T : Twists e B) : Block.{u} S :=
  { B with a := fun i j => (Fintype.card T.K : ℂ)⁻¹ *
      ∑ k, ∑ p, ∑ q, B.a p q * conj (T.m k p i) * T.m k q j }

def Statement : Prop :=
  EllipticMatrix.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (e : Weighted.HeightImage G.α ≃+ Λ),
    FullLattice Λ → centralLattice S e →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (B : Block.{u} S) (T : Twists e B),
    (∀ f g s, integrand e (average T) f g s = (Fintype.card T.K : ℂ)⁻¹ *
      ∑ k : T.K, integrand e B f g (k.val + s)) ∧
    periodic e (average T) Set.univ ∧
    (∀ f g, (∫ s, integrand e (average T) f g s ∂σ) = ∫ s, integrand e B f g s ∂σ) ∧
    ∀ U : Set (Test G),
    (∀ f ∈ U, S.cusp (G.tests.classOf f)) →
    (∀ f ∈ U, ∀ z, Hecke.TestFunction.leftTranslate (rationalPoints.map S.A.i z) f ∈ U) →
    (∀ l, IsIso ((S.P l).L.L.levi ≫ (S.P l).L.L.incl) →
      ∀ f ∈ U, ∀ x, (S.P l).diff (G.tests.classOf f) x = 0) →
    separates e B U →
    (∀ f ∈ U, ∀ g ∈ U, (∫ s, integrand e B f g s ∂σ) =
      S.left (G.tests.classOf f) (G.tests.classOf g) +
      S.right (G.tests.classOf f) (G.tests.classOf g)) →
    (∀ i j, (average T).a i j = 0) ∧
    ∀ f g, (∫ s, integrand e B f g s ∂σ) = 0

#check Twists.acts
#check average
#check Statement

end Langlands.Stabilization.Local.EllipticAverage
