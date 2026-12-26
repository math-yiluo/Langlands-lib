import Langlands.Stabilization.Geometric.UnipotentRadicalCoordinates

/-! # Unimodularity of central height domains and their subgroup intersections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable
  GlobalCentralTorus.domain_locallyCompact

/-- A central height domain is unimodular, as are its intersections with the
coefficient images of connected reductive and smooth connected unipotent
closed subgroups. -/
def HeightUnimodularityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (Z : GlobalCentralTorus G) (V : Finset (Place F)),
    (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) → ∀ (i : G.Index),
    let H := Z.domain V (G.indices V i)
    (∀ h : H, modularCharacter h = 1) ∧
    ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (f : C ⟶ (G.component i).G),
      IsClosedSubgroup f →
      (IsConnectedReductive C ∨ (Smooth C.X.hom ∧ ConnectedSpace C.X.left ∧ IsUnipotent C)) →
      ∀ (L : Subgroup H) [LocallyCompactSpace L],
        (∀ x : H, x ∈ L ↔ x.val ∈ Set.range (G.coefficientImage V i f)) →
        ∀ a : L, modularCharacter a = 1

end Langlands.Stabilization.Geometric
