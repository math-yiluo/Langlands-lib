import Langlands.Stabilization.Local.EllipticPairing
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Representation.Hecke.TestFunction

/-! # The ambient elliptic matrix on a fixed central character, MW X.3.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.EllipticMatrix
open GroupScheme Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open HarmonicAnalysis EllipticPairing
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {t : Weighted.LocalTriplet G} (S : Family t)
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage G.α ≃+ Λ)

def height (z : rationalPoints S.A.A.toGrp) : Λ :=
  e ((Weighted.twistedHeight G.α).linear (Additive.ofMul (rationalPoints.map S.A.i z)))

/-- A lattice basis for the heights of the fixed split centre, in the given real space. -/
def centralLattice : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ E), ∀ x : Λ,
    (∃ z, height S e z = x) ↔ ∀ i, ∃ k : ℤ, b.coord i x.val = (k : ℝ)

structure Block where
  J : Type
  [fin : Fintype J]
  χ : rationalPoints S.A.A.toGrp →* Circle
  n : J → ℕ
  τ : ∀ i, Fin (n i) → TemperedOmega.{u} G
  c : ∀ i, Fin (n i) → ℂ
  central : ∀ i k z v, (τ i k).π.representation (rationalPoints.map S.A.i z) v =
    (χ z : ℂ) • v
  a : J → J → ℂ

attribute [instance] Block.fin

abbrev Test (G : SourceSpace F) := SchwartzBruhat (rationalPoints G.G)

variable {S} (B : Block.{u} S)

def tr (i : B.J) (s : RealTorus Λ) (f : Test G) : ℂ :=
  ∑ k, B.c i k * (B.τ i k).traceAt e s f

def integrand (f g : Test G) (s : RealTorus Λ) : ℂ :=
  ∑ i, ∑ j, B.a i j * conj (tr e B i s f) * tr e B j s g

def separates (U : Set (Test G)) : Prop :=
  ∀ d : B.J → ℂ, (∀ f ∈ U, ∑ i, d i * tr e B i 0 f = 0) → ∀ i, d i = 0

def periodic (U : Set (Test G)) : Prop :=
  ∀ k : RealTorus Λ, (∀ z, phase (height S e z) k = 1) →
    ∀ f ∈ U, ∀ g ∈ U, ∀ s, integrand e B f g (k + s) = integrand e B f g s

def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (e : Weighted.HeightImage G.α ≃+ Λ),
    FullLattice Λ → centralLattice S e →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (B : Block.{u} S) (U : Set (Test G)),
    (∀ f ∈ U, S.cusp (G.tests.classOf f)) →
    (∀ f ∈ U, ∀ z, Hecke.TestFunction.leftTranslate (rationalPoints.map S.A.i z) f ∈ U) →
    (∀ l, IsIso ((S.P l).L.L.levi ≫ (S.P l).L.L.incl) →
      ∀ f ∈ U, ∀ x, (S.P l).diff (G.tests.classOf f) x = 0) →
    separates e B U → periodic e B U →
    (∀ f ∈ U, ∀ g ∈ U, (∫ s, integrand e B f g s ∂σ) =
      S.left (G.tests.classOf f) (G.tests.classOf g) +
      S.right (G.tests.classOf f) (G.tests.classOf g)) →
    (∀ f ∈ U, ∀ g ∈ U, ∀ s, integrand e B f g s = 0) ∧ ∀ i j, B.a i j = 0

#check centralLattice
#check integrand
#check Statement

end Langlands.Stabilization.Local.EllipticMatrix
