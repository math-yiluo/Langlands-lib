import Langlands.Stabilization.Local.Archimedean.RationalPhi
import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient
import Langlands.Stabilization.Local.WeightedReal.CompactFiniteTests

/-! # Compact classes in the real almost compact quotient (MW IX.5.14) -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe u

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0})

/-- Compact tests with finite translates and the regular twisted source integrals. -/
def realFiniteTests {K : Type u} (r : K → rationalPoints G → rationalPoints G) : Tests where
  Test := compactFiniteTests V r
  haar := { Line := ℂ, coord := LinearEquiv.refl ℂ ℂ }
  Index := Regular α
  orbital p := (realSourceForm V D p h).comp (compactFiniteTests V r).subtype

/-- Vanishing on regular classes disjoint from a fixed compact set. -/
def RealOrbitSupport (f : rationalPoints G → ℂ) : Prop :=
  ∃ C : Set (rationalPoints G), IsCompact C ∧ ∀ p : Regular α,
    (∀ y, (rationalTwist α).conj y p.val ∉ C) →
    Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f = 0

/-- The compact invariant quotient embeds into the almost compact invariant quotient.
On finite translates, its image is detected by regular orbital support. -/
def RealCompactSupportStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α)
    (n : ℕ) (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a))
    {K : Type u} (r : K → rationalPoints G → rationalPoints G),
    let W := Fin n → ℝ
    let H := realHeight χ a
    let A := realFiniteTests V D h r
    let Q := realIac V D h χ a
    let π := (almostCompactKernel V W H (realSourceKernel V D h)).mkQ
    (∀ k x, H (r k x) = H x) →
    ∃! j : A.Q →ₗ[ℂ] Q,
      (∀ g : compactFiniteTests V r,
        j (A.classOf g) = π (includeCompactTest V W hH g.val)) ∧
      Function.Injective j ∧
      (∀ q, j q ∈ finiteHeightQuotient V W H (realSourceKernel V D h) r) ∧
      (∀ f ∈ finiteAlmostCompact V W H r, π f ∈ LinearMap.range j ↔ RealOrbitSupport D f.val)

end Langlands.Stabilization.Local.Archimedean
