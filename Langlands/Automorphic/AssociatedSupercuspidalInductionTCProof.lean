import Langlands.Automorphic.AssociatedFactorTCStatement
import Langlands.Automorphic.AssociatedSupercuspidalInductionProof

/-! # Henniart's Théorème 2.4 over totally complex base fields -/

set_option autoImplicit false

universe u uV uP uQ

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

/-- Henniart (2000), Théorème 2.4 for totally complex base fields, by specialization
of `associatedSupercuspidalInduction`. -/
theorem associatedSupercuspidalInductionTC :
    AssociatedSupercuspidalInductionTCStatement.{u, uV, uP, uQ} := by
  intro c hc F E _ _ _ _ _ _ _ _ r S T hIrred hUnitary hCentral hAssociated P v hIr hAdm
  exact associatedSupercuspidalInduction.{u, uV, uP, uQ} c hc F E S T
    hIrred hUnitary hCentral hAssociated P v hIr hAdm

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
