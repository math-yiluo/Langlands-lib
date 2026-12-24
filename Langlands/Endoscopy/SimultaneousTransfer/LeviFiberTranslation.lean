import Langlands.Endoscopy.SimultaneousTransfer.LeviChamber

/-! # Central translations of rational orbit transversals -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Weighted
open scoped PointInstances
universe u v

/-- A central translation regular at both ends transports a transversal of
ambient rational classes in one geometric fiber to the translated fiber.
Only the initial representatives have to lie in the chamber. -/
def LeviFiberTranslationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    (C : Set (rationalPoints (geometricGroup M))) (p : Regular (geometricTwist β))
    (z : rationalPoints M), L.GeometricChamber C → p.val ∈ C →
    InvariantClass α (L.geometricInclusion p.val) →
    z ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) →
    let q := baseChangeBasePoint (toAlgebraicClosure F) M z * p.val
    Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion p.val)) →
    Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion q)) →
    ∀ {I : Type v} (m : I → rationalPoints M),
      (∀ i, m i ∈ LeviCoordinates.rationalPart C) →
      MatchingRepresentatives (rationalTwist α) ⊤ (rationalFiber α (L.geometricInclusion p.val))
        (fun i => L.chart.j (m i)) →
      MatchingRepresentatives (rationalTwist α) ⊤ (rationalFiber α (L.geometricInclusion q))
        (fun i => L.chart.j (z * m i)) ∧
      ∀ i, L.Toral (m i) ∧ L.Toral (z * m i) ∧
        (rationalTwist α).centralizer (L.chart.j (m i)) ≤ L.chart.i.toMonoidHom.range ∧
        (rationalTwist α).centralizer (L.chart.j (m i)) =
          (rationalTwist α).centralizer (L.chart.j (z * m i))

end Langlands.Endoscopy.SimultaneousTransfer
