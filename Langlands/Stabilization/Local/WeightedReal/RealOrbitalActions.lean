import Langlands.Stabilization.Local.WeightedReal.DerivedSplitting
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer

/-! # The orbital subspace of the real geometric dual -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- View a continuous form on the invariant quotient as a linear form on raw tests. -/
def orbitalPull (A : ArchOrbital.{0,0,0}) :
    (A.Q →L[ℂ] ℂ) →ₗ[ℂ] (A.tests.Test →ₗ[ℂ] ℂ) where
  toFun δ := (δ.comp A.proj).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

/-- Neutral stabilizers of all real twisted points. -/
abbrev realNeutral (C : ∀ p, RealCentralizer α p) (p : rationalPoints G) :=
  neutralPoints (C p).i

theorem realNeutral_le (C : ∀ p, RealCentralizer α p) (p : rationalPoints G) :
    realNeutral C p ≤ (rationalTwist α).centralizer p :=
  (schemeCentralizer G α p (C p).Z (C p).i (C p).represents).2.1

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (D : SourceData α) (C : ∀ p, RealCentralizer α p)

/-- Absolute convergence for the neutral stabilizers, including singular points. -/
def RealOrbitalIntegrable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
    (D : SourceData α) (C : ∀ p, RealCentralizer α p) : Prop :=
  ∀ (t : OrbitalDatum (realNeutral C)) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
    Integrable (weightedOrbit (rationalTwist α) t.point (realNeutral_le C t.point) D.ω f.val)
      t.orbit.ν

/-- All orbital generators in the chosen real chart and source measure frame. -/
abbrev realOrbitForm (hint : RealOrbitalIntegrable V D C) :=
  orbitalForm (rationalTwist α) (realNeutral C) (realNeutral_le C) D.ω
    (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G)).subtype hint

/-- The continuous forms on the real invariant quotient with orbital pullback. -/
def realOrbital (h : Transfer.Archimedean.OrbitalStatement.{0})
    (hint : RealOrbitalIntegrable V D C) :
    Submodule ℂ ((realArchOrbital V D h).Q →L[ℂ] ℂ) :=
  (orbitalSpan (realOrbitForm V D C hint)).comap (orbitalPull (realArchOrbital V D h))

set_option maxHeartbeats 1500000 in
/-- Descent criterion and the orbital case of MW V.2.1 (7) and (8). -/
def RealOrbitalActionsStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (C : ∀ p, RealCentralizer α p)
    (hint : RealOrbitalIntegrable V D C),
    let A := realArchOrbital V D h
    let O := realOrbitForm V D C hint
    let M := realOrbital V D C h hint
    Function.Injective (orbitalPull A) ∧
    (M.map (orbitalPull A) = orbitalSpan O ↔
      ∀ t, Continuous[A.topology, _] (O t) ∧ A.tests.kernel ≤ LinearMap.ker (O t)) ∧
    M ≤ realGeom V D h ∧ ClosedUnderAffineCharacters V D h M ∧
    (∀ (m : rationalPoints G → ℂ) (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m),
      (∀ x y, m ((rationalTwist α).conj x y) = m y) →
      ∀ δ ∈ M, ∃! ε : A.Q →L[ℂ] ℂ, ε ∈ M ∧
        ∀ f, ε (A.proj f) = δ (A.proj (smoothTestMul V hm f))) ∧
    ∀ (z : centralPoints G) (δ ε : A.Q →L[ℂ] ℂ),
      (∀ f, ε (A.proj f) = δ (A.proj (ArchIntegrals.Central.pull V z f))) →
      (ε ∈ M ↔ δ ∈ M)

#check RealOrbitalIntegrable
#check realOrbital
#check RealOrbitalActionsStatement

end Langlands.Stabilization.Local.WeightedReal
