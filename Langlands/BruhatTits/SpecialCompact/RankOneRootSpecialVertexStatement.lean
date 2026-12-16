import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.Geometry.Building.SpecialCompact

/-! # A special apartment vertex for a prescribed root element in relative type A₁ -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building

namespace Langlands.BruhatTits.SpecialCompact

/-- A special vertex whose compact subgroup contains `g` together with an
opposite pair giving a normalizer representative `p.1 * g * p.2`. -/
def IsSpecialVertexForRootElement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (B : ParahoricBuildingData G) (a : characterLattice B.S)
    (g : rationalPoints G) (x : B.Apartment) : Prop :=
  B.apartment.IsSpecialApartmentVertex x ∧ g ∈ B.apartment.specialCompactSubgroup x ∧
    ∃ p : rationalPoints G × rationalPoints G, RelativeRoot.IsOppositeFactorPair B.i a g p ∧
      p.1 ∈ B.apartment.specialCompactSubgroup x ∧ p.2 ∈ B.apartment.specialCompactSubgroup x

/-- In relative type A₁ every nonidentity rational root element and its
opposite factors belong to the compact subgroup at a common special vertex
of the chosen reduced apartment. -/
def RankOneRootSpecialVertexStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (D : KPBuildingDatum G), D.SatisfiesGroupAxioms →
    ∀ a : characterLattice D.base.S, relativeRoots D.base.i = {a, -a} →
      ∀ g : rationalPoints G, g ∈ (RelativeRoot.subgroup D.base.i a).carrier (Over.mk (𝟙 _)) →
        g ≠ 1 → ∃ x : D.base.Apartment, IsSpecialVertexForRootElement D.base a g x

end Langlands.BruhatTits.SpecialCompact
