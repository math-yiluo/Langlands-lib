import Langlands.Stabilization.Spectral.AdelicSemiFinite
import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.Endoscopy.Transfer.Orbital
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement

/-! # Stable semi-finite representations in a rational inner chart -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints Langlands.Stabilization.Geometric Langlands.GroupScheme
open GaloisPointComparison Endoscopy.SimultaneousTransfer QuotientIntegration
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

namespace AdelicTwist

variable (D : AdelicTwist F G) (u : Place F)

/-- The action of the origin over the actual completion. -/
abbrev localTwist := (GroupScheme.baseChange (baseMap F (AtPlace F u))).mapIso D.theta.asIso

/-- Rational points after base change are the local group coordinates of adeles. -/
def localPoints (G : GroupScheme (Spec (CommRingCat.of F))) (u : Place F) :
    rationalPoints (baseChanged F (AtPlace F u) G) ≃* PlaceGroupPoints F G u := by
  cases u with
  | inl t => exact baseChangeCoeffEquiv F t.Completion G
  | inr t => exact baseChangeCoeffEquiv F (FiniteCompletion F t) G

/-- Conjugation in the local chart, in the coordinates of the product test. -/
def placeTwist : PlaceGroupPoints F G u ≃* PlaceGroupPoints F G u :=
  ((localPoints G u).symm.trans (rationalPoints.mapEquiv (D.localTwist u))).trans (localPoints G u)

abbrev RegularPoint := Endoscopy.SimultaneousTransfer.Regular (D.localTwist u)

def regularCoord (p : D.RegularPoint u) := localPoints G u p.val

abbrev stabilizer (p : D.RegularPoint u) :=
  (Endoscopy.TwistedSpace.ofAut (D.placeTwist u)).centralizer (D.regularCoord u p)

/-- Extension of scalars on local group coordinates. -/
def geometricPoint (G : GroupScheme (Spec (CommRingCat.of F))) (u : Place F)
    (x : PlaceGroupPoints F G u) :=
  baseChangeBasePoint (toAlgebraicClosure (AtPlace F u)) (baseChanged F (AtPlace F u) G)
    ((localPoints G u).symm x)

/-- Quotient measures for all strongly regular orbits. Geometric conjugacy
transports centralizer Haar measures, and a transversal selects each rational
class in the stable class once. -/
structure StableMeasures where
  dg : Measure (PlaceGroupPoints F G u)
  [haar : dg.IsHaarMeasure]
  orbit : ∀ p : D.RegularPoint u, OrbitMeasure dg (D.stabilizer u p)
  transport : ∀ p q : D.RegularPoint u,
    let b := toAlgebraicClosure (AtPlace F u)
    let a := (GroupScheme.baseChange b).mapIso (D.localTwist u)
    ∀ x, (rationalTwist a).conj x (geometricPoint G u (D.regularCoord u p)) =
      geometricPoint G u (D.regularCoord u q) →
    ∃ e : D.stabilizer u p ≃ₜ* D.stabilizer u q,
      (∀ z, geometricPoint G u (e z).val = x⁻¹ * geometricPoint G u z.val * x) ∧
      MeasurePreserving e (orbit p).dh (orbit q).dh
  reps : ∀ p : D.RegularPoint u, StableRepresentatives (D.localTwist u) p

/-- The data for the quasi-split inner case of X.5.5. -/
structure Stability where
  quasiSplit : IsQuasiSplit G
  inner : GeometricallyInner D.theta.asIso
  trivial : D.omega = 1
  measures : ∀ u : Place F, D.StableMeasures u

end AdelicTwist

namespace AdelicTwist.Stability

variable {D : AdelicTwist F G} (A : D.Stability) (K : AdelicLevels F G)
  (V : Finset (FinitePlace F))

/-- Stable integral without the common discriminant factor. -/
def orbital (u : Place F) (p : D.RegularPoint u) (h : PlaceGroupPoints F G u → ℂ) : ℂ :=
  ∑ q ∈ ((A.measures u).reps p).reps,
    Endoscopy.Transfer.twistedOrbitalIntegral (D.placeTwist u) (D.regularCoord u q)
      ((A.measures u).orbit q) 1 h

/-- Local vanishing with convergence of the individual orbital integrals. -/
def Null (u : Place F) (h : PlaceGroupPoints F G u → ℂ) : Prop :=
  ∀ p : D.RegularPoint u,
    Integrable (weightedOrbit (Endoscopy.TwistedSpace.ofAut (D.placeTwist u)) (D.regularCoord u p)
      le_rfl 1 h) ((A.measures u).orbit p).ν ∧ A.orbital u p h = 0

/-- All infinite places together with the displayed finite places. -/
def places (V : Finset (FinitePlace F)) : Finset (Place F) := Finset.univ.disjSum V

/-- A pure test in the group coordinate with the prescribed units outside. -/
def Decomposed (h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ) (f : D.Test) : Prop :=
  ∀ x : AdelicGroupPoints F G, f.val x =
    if ∀ p ∉ V, atPlace F G (.inr p) x ∈ K.L p then
      ∏ u ∈ places V, h u (atPlace F G u x) else 0

/-- The generators of the local vanishing condition on tests at `V`. -/
def nullTests : Set D.Test :=
  {f | ∃ h, Decomposed K V h f ∧ ∃ u ∈ places V, A.Null u (h u)}

/-- Stability at the indicated finite set, evaluated after adjoining the units. -/
def StableAt (tr : D.Test → ℂ) : Prop := ∀ f ∈ A.nullTests K V, tr f = 0

end AdelicTwist.Stability

namespace AdelicSpectrum

variable {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- MW X.5.5, stability on all decomposed tests with a stably null factor. -/
def IsStableSemiFinite [IsAffineHom G.X.hom] (S : AdelicSpectrum.{v,w} D K ram I)
    (A : D.Stability) (N : AdelicSpectralNorms D) (a : I → ℂ) : Prop :=
  S.IsSemiFinite N a ∧ ∀ V, ram ⊆ V → A.StableAt K V (S.trace a)

end AdelicSpectrum

end Langlands.Stabilization.Spectral
