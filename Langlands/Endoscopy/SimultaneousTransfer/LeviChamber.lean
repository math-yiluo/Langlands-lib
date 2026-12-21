import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.GroupScheme.GaloisPointRational

/-! # Rational descent for a geometric Levi chamber -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped PointInstances
universe u

namespace LeviCoordinates
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)

/-- Geometric Levi group homomorphism, without the shift of the twisted origin. -/
def geometricGroupMap : rationalPoints (geometricGroup M) →* rationalPoints (geometricGroup G) :=
  rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map (L.levi ≫ L.incl))

/-- The locus is stable under Galois and twisted Levi conjugation.
Every geometric ambient transporter between its images belongs to the Levi. -/
def GeometricChamber (C : Set (rationalPoints (geometricGroup M))) : Prop :=
  (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ m ∈ C,
    rationalConjugate F (AlgebraicClosure F) M σ m ∈ C) ∧
  (∀ m ∈ C, ∀ t, (rationalTwist (geometricTwist β)).conj t m ∈ C) ∧
  ∀ m ∈ C, ∀ n ∈ C, ∀ x,
    (rationalTwist (geometricTwist α)).conj x (L.geometricInclusion m) = L.geometricInclusion n →
    x ∈ L.geometricGroupMap.range

/-- Rational elements of the Levi whose extensions lie in the chamber. -/
def rationalPart (C : Set (rationalPoints (geometricGroup M))) : Set (rationalPoints M) :=
  (baseChangeBasePoint (toAlgebraicClosure F) M) ⁻¹' C

/-- Geometric twisted conjugacy into the image of a locus. -/
def enters (C : Set (rationalPoints (geometricGroup M)))
    (p : rationalPoints (geometricGroup G)) : Prop :=
  ∃ x, (rationalTwist (geometricTwist α)).conj x p ∈ L.geometricInclusion '' C
end LeviCoordinates

/-- Intersection with a geometric chamber descends to the rational field,
and every rational transporter between chamber points lifts to the rational Levi. -/
def LeviChamberStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    (C : Set (rationalPoints (geometricGroup M))), L.GeometricChamber C →
    let D := LeviCoordinates.rationalPart C
    (∀ p : rationalPoints G,
      (∃ x, (rationalTwist α).conj x p ∈ L.chart.j '' D) ↔
      L.enters C (baseChangeBasePoint (toAlgebraicClosure F) G p)) ∧
    ∀ m ∈ D, ∀ n ∈ D, ∀ x, (rationalTwist α).conj x (L.chart.j m) = L.chart.j n →
      ∃ t, L.chart.i t = x ∧ (rationalTwist β).conj t m = n

end Langlands.Endoscopy.SimultaneousTransfer
