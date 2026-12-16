import Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- In a covered diagram the elliptic coordinates determine a simultaneous family. -/
theorem projectionInjective : ProjectionInjectiveStatement.{u,v,w} := by
  intro D hcov x y hxy
  have htop (e : D.E) : x.val (D.top e) = y.val (D.top e) := congrFun hxy e
  apply Subtype.ext
  funext i
  rcases hcov i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
  · exact htop e
  · calc
      x.val (D.pair e r) = D.restrict e r (x.val (D.top e)) := (x.property.2.1 e r).symm
      _ = D.restrict e r (y.val (D.top e)) := congrArg (D.restrict e r) (htop e)
      _ = y.val (D.pair e r) := y.property.2.1 e r

end Langlands.Endoscopy.SimultaneousTransfer
