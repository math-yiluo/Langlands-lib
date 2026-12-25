import Langlands.Endoscopy.CoTempered.MixedRowCoordinates

/-! # Proof of the common coordinates from the row labels -/

namespace Langlands.Endoscopy.CoTempered
universe u g r i o w t v k a l

/-- The coordinates `MixedScalar.Coordinates.ofLabels` at a segment label of
`C.ρ` have the given names and that label. -/
theorem starRowCoordinates : StarRowCoordinatesStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ L G Λ S A W _ c Z C names tensor pres infinitesimal ⟨δ, hδ⟩
  exact ⟨MixedScalar.Coordinates.ofLabels Z names tensor δ hδ pres infinitesimal, rfl, hδ⟩

end Langlands.Endoscopy.CoTempered
