import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities
import Langlands.Endoscopy.Weighted.DiagramWeylQuotientProof
import Langlands.Endoscopy.Weighted.DiagramIntegralWeylProof

/-! # Proof of the integral torus correction in the change of diagram -/

namespace Langlands.Endoscopy.Weighted

universe u v

/-- The change of diagram follows from the compatibility of the changed projection
and the existence of integral Weyl lifts, by `DiagramWeylChange.change`. -/
theorem diagramWeylChange_of (hQ : DiagramWeylQuotientStatement.{u, v})
    (hI : DiagramIntegralWeylStatement.{u, v}) : DiagramWeylChangeStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X B O ε Q A
  obtain ⟨⟨M⟩, ⟨N⟩, hW⟩ := hI Q
  exact ⟨(hQ A).1, ⟨M, N, hW A M N⟩, fun I => DiagramWeylChange.change I⟩

/-- The integral torus correction for every geometric Weyl move of an unramified diagram. -/
theorem diagramWeylChange : DiagramWeylChangeStatement.{u, v} :=
  diagramWeylChange_of diagramWeylQuotient diagramIntegralWeyl

end Langlands.Endoscopy.Weighted
