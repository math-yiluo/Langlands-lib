import Langlands.Stabilization.Local.Archimedean.RealCompactSupport
import Langlands.Stabilization.Local.Archimedean.RealCompactIntegral

/-! # From distributional support to compact real classes (MW IX.5.14) -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Real twisted group, regular orbital coordinates and height coordinates at one Levi. -/
structure RealLevi where
  G : GroupScheme (Spec (CommRingCat.of ℝ))
  [aff : IsAffine G.X.left]
  [lft : LocallyOfFiniteType G.X.hom]
  [affHom : IsAffineHom G.X.hom]
  α : G ≅ G
  V : Type
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [chart : ChartedSpace V (rationalPoints G)]
  [lie : LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  D : SourceData α
  orbital : Transfer.Archimedean.OrbitalStatement.{0}
  n : ℕ
  χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c}
  a : Fin n → ℝ
  smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a)
  K : Type
  r : K → rationalPoints G → rationalPoints G
  invariant : ∀ k x, realHeight χ a (r k x) = realHeight χ a x

attribute [instance] RealLevi.aff RealLevi.lft RealLevi.affHom RealLevi.norm RealLevi.space
  RealLevi.fd RealLevi.chart RealLevi.lie

namespace RealLevi
variable (X : RealLevi)

abbrev tests := realFiniteTests X.V X.D X.orbital X.r
abbrev H := realHeight X.χ X.a
abbrev Z := Fin X.n → ℝ
abbrev smoothTest := ManifoldTestFunction 𝓘(ℝ, X.V) (rationalPoints X.G)
abbrev ac := almostCompact X.V X.Z X.H
abbrev Iac := realIac X.V X.D X.orbital X.χ X.a
abbrev project := (almostCompactKernel X.V X.Z X.H (realSourceKernel X.V X.D X.orbital)).mkQ
abbrev finiteClasses := finiteHeightQuotient X.V X.Z X.H (realSourceKernel X.V X.D X.orbital) X.r

/-- Inclusion in the almost compact quotient in fixed Haar coordinates. -/
def Includes (j : X.tests.Q →ₗ[ℂ] X.Iac) : Prop :=
  ∀ g : compactFiniteTests X.V X.r,
    j (X.tests.classOf g) = X.project (includeCompactTest X.V X.Z X.smooth g.val)

/-- Orbital evaluation of a class by height cutoffs equal to one near the
projected distributional support. -/
def EvaluatedBy {S : Submodule ℂ (X.smoothTest →ₗ[ℂ] ℂ)} (q : X.Iac) (F : S → ℂ) : Prop :=
  ∀ f : X.ac, X.project f = q → ∀ δ : S, ∀ b : ManifoldTestFunction 𝓘(ℝ, X.Z) X.Z,
    (∀ z ∈ X.H '' orbitalTestSupport δ.val, ∀ᶠ y in 𝓝 z, b.val y = 1) →
    F δ = δ.val (cutoffFamily X.V X.Z X.H f b)

end RealLevi

/-- Compactness detection in IX.5.14 from the distributional bound of IX.5.13 (3).
The set of distributions need only contain the regular forms for this implication. -/
def RealSupportDetectionStatement : Prop :=
  ∀ (X : RealLevi) (S : Submodule ℂ (X.smoothTest →ₗ[ℂ] ℂ))
    (j : X.tests.Q →ₗ[ℂ] X.Iac), X.Includes j →
    (∀ p, realSourceForm X.V X.D p X.orbital ∈ S) →
    ∀ (q : X.Iac) (F : S → ℂ), X.EvaluatedBy q F →
    (q ∈ X.finiteClasses → HasRealOrbitalBound X.α F → q ∈ LinearMap.range j) ∧
    (q = 0 → ∀ δ : S, (X.H '' orbitalTestSupport δ.val).Finite → F δ = 0)

end Langlands.Stabilization.Local.Archimedean
