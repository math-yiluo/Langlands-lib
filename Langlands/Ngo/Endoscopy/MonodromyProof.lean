import Langlands.Ngo.Endoscopy.MonodromyRealization
import Langlands.Ngo.Endoscopy.MonodromyNormal

/-! # Monodromy of pointed discrete étale torsors -/

universe u v

namespace Langlands.Ngo.EtaleRightTorsor

/-- Realization, rigidity and comparison of pointed discrete torsors,
with existence of monodromy on normal bases. -/
theorem monodromy : MonodromyStatement.{u, v} := by
  intro X _ _ Ω _ _ x D _
  refine ⟨Monodromy.realize, (fun P => Monodromy.unique P (x := x)), ?_, Monodromy.normal x⟩
  intro P p ρ hp E _ f Q q hq
  exact Monodromy.comparison f p ρ hp q hq

end Langlands.Ngo.EtaleRightTorsor
