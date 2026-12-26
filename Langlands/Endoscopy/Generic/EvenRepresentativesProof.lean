import Langlands.Endoscopy.Generic.EvenRepresentatives
import Langlands.Endoscopy.Generic.EvenPrincipalProof
import Langlands.Endoscopy.Generic.OrbitRepresentatives
import Langlands.Endoscopy.Tempered.EvenNilFiniteProof

/-! # Selecting regular orbits for the special orthogonal group -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
universe v

theorem evenRepresentatives : EvenRepresentativesStatement.{v} := by
  intro F _ _ _ _ _ m d X hx hn hq
  let _ := evenAdjoint m d
  refine OrbitRepresentatives.choose (evenPoints m d) (fun y : lieSpace m d => y.val)
    (fun _ _ => rfl) (evenNilFinite F m d) (2*m) (fun y => EvenNegative.{v} m d y.val)
    ?_ X hx hn hq
  intro y hy hreg
  obtain ⟨g,hg⟩ := evenPrincipal.{v} F m d y hy hreg
  refine ⟨g⁻¹,?_⟩
  change EvenNegative.{v} m d ((g⁻¹).val.val * y.val * ((g⁻¹).val⁻¹).val)
  rwa [Subgroup.coe_inv,inv_inv]

end Langlands.Endoscopy.Generic
