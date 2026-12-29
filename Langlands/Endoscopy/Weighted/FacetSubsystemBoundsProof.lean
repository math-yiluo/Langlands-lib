import Langlands.Endoscopy.Weighted.FacetBoundTransport
import Langlands.Endoscopy.Weighted.FacetSubsystemDisplacement

/-! # Ambient bounds for motions of a full-rank subsystem -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- A motion between two subgroup apartments carries the ambient bounds and
the ambient character heights between the corresponding ambient apartments. -/
theorem facetCrossExtension : FacetCrossExtensionStatement.{i,x,y,r,u} := by
  intro D R S U k _ _ N hp hr F _ _ _ _ A B P C M W t hC ht h i hi g _ s hs v w hv hw m hm
  obtain ⟨c, hfix, hS, -, hb⟩ :=
    SubsystemMotion.transported_displacement hp hr hC ht hi hs hv hw hm
  have hR := SubsystemMotion.displacement_zero hi hs hm hfix hS hb
  constructor
  · intro χ
    have e := hm.height (characterRestrict i χ)
    rw [hi.character χ] at e
    rw [Chart.valuationHeight_map (L := M) (C := C), Category.assoc]
    exact e
  · intro d X
    exact (SubsystemMotion.splitBound_add_iff (C.rechart (g ≫ i.hom.hom))
      (w := w) hR d _).symm.trans (hb d X)

/-- Ordinary subsystem motion is the case of the identity change of chart. -/
theorem subsystemBounds : SubsystemBoundsStatement.{i,x,y,r,u} := by
  intro D R S U k _ _ N hp hr F _ _ _ _ A B P C M W t hC ht h i hi v w hv hw m hm
  exact (LeadingMotion.extend facetCrossExtension hp hr hC ht hi hv hw hm).bounds

end Langlands.Endoscopy.Weighted.Facet
