import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Stabilization.Descent.ClassSupport
import Langlands.Stabilization.Geometric.MWOrdinaryHyperspecial

/-! # Integral level coordinates outside a finite set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.StableCorrespondence Descent.HeightTransfer

variable {F : Type} [Field F] [NumberField F]

namespace Descent.GeometricCoefficients

local instance affineTripletGroup (X : Triplet F) : IsAffine X.group.G.X.left :=
  letI := X.group.reductive.isAffineHom
  isAffine_of_isAffineHom X.group.G.X.hom

/-- A choice of finitely many regular functions generating the coordinate
ring of the underlying affine group over the number field. -/
structure IntegralCoordinates (X : Triplet F) where
  n : ℕ
  generators : Fin n → AffineCoordinateRing F X.group.G.X
  generate : Algebra.adjoin F (Set.range generators) = ⊤

/-- Test integrality in the completed group via its affine coordinates. -/
def IntegralCoordinates.points {X : Triplet F} (c : IntegralCoordinates X) (v : FinitePlace F) :
    Set (rationalPoints (atCompletion X.space (.inr v)).group) :=
  project F X.group.G (FiniteCompletion F v) ⁻¹'
    generatorIntegralPoints F X.group.G c.generators v

/-- For almost all finite places off the given set, the chosen level
consists of the points integral in a single choice of coordinates. -/
def Input.IntegralLevels {V : Finset (Place F)} (A : Input F V) : Prop :=
  ∃ c : IntegralCoordinates A.X, ∀ᶠ v : FinitePlace F in cofinite,
    ∀ h : (Sum.inr v : Place F) ∉ V, A.levelSet v h = c.points v

end Descent.GeometricCoefficients

/-- Each adelic point meets integral levels almost everywhere. Two
families on the same triplet agree outside a finite set even if their
integral coordinates differ. -/
def MWIntegralLevelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (A : Input F V), A.IntegralLevels →
    (∀ x : AdelicGroupPoints F A.G, ∀ᶠ v : FinitePlace F in cofinite,
      ∀ h : (Sum.inr v : Place F) ∉ V,
      (A.coord (.inr v)).symm (atPlace F A.G (.inr v) x) ∈ A.levelSet v h) ∧
    ∀ (B : Input F V), A.X = B.X → B.IntegralLevels → ∃ E, A.AgreeOutside B E

end Langlands.Stabilization
