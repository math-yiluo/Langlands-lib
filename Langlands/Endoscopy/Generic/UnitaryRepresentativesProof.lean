import Langlands.Endoscopy.Generic.UnitaryRepresentatives
import Langlands.Endoscopy.Generic.UnitaryPrincipalProof
import Langlands.Endoscopy.Generic.OrbitRepresentatives
import Langlands.Endoscopy.Tempered.UnitaryNilFiniteProof

/-! # Selecting regular orbits for the unitary group -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan QuasiSplitUnitary
open scoped _root_.Matrix

theorem unitaryRepresentatives : UnitaryRepresentativesStatement := by
  intro F _ _ _ _ _ a _ n X hx hn hq
  let _ := unitaryAdjoint a (n+1)
  refine OrbitRepresentatives.choose (groupOf (conjugation a) (n+1))
    (fun y : lieSpace a (n+1) => y.val) (fun _ _ => rfl) (unitaryNilFinite F a (n+1)) n
    (fun y => ∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ y.val = (upper t)ᵀ)
    ?_ X hx hn hq
  intro y hy hreg
  obtain ⟨g,t,ht,hg⟩ := unitaryPrincipal F a n y hy hreg
  refine ⟨g⁻¹,t,ht,?_⟩
  change (g⁻¹).val.val * y.val * ((g⁻¹).val⁻¹).val = (upper t)ᵀ
  rwa [Subgroup.coe_inv,inv_inv]

end Langlands.Endoscopy.Generic
