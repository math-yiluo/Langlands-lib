import Langlands.Endoscopy.CoTempered.MixedCatalogCoordinates

/-! # Construction of common coordinates on the assigned row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedKeys MixedScalar
open scoped Classical
universe u g r i o w t v k a l s

/-- Use the unique segment label on the assigned row and the same tensor names
for the common coordinates and both smaller presentations in case (4c). -/
theorem mixedCatalogCoordinates : MixedCatalogCoordinatesStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro catalog indices parity keys segment inf complete V grp top L G Λ S A U M assigned trace
    indexed range coord det W dec c Z C pres co hC
  obtain ⟨I, tensor, flip, shape⟩ := catalog indices parity c M coord det
  obtain ⟨δ, hδ, unique⟩ := ((segment L G A indexed).2 c Z).2.2 C
  have bound := (residualBound c.pres).trans c.inRange.1.bound
  have hi := inf complete c.mark (U.source c.pres.residual bound co) U.J
    (assigned _ _ _) A c.inRange.2 trace
  let D := Coordinates.ofLabels (C := C) Z I tensor δ hδ pres hi
  refine ⟨D, ?_, tensor, flip, shape, keys c C hC range I id rfl rfl (fun _ _ => rfl)⟩
  intro b
  change Z.Z.f b = C.ρ ↔ b = δ
  exact ⟨unique b, fun h => h ▸ hδ⟩

end Langlands.Endoscopy.CoTempered
