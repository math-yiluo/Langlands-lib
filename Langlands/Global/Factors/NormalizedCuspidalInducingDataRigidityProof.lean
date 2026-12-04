import Langlands.Global.Factors.NormalizedCuspidalInducingDataRigidityStatement
import Langlands.Global.Factors.CuspidalInducingDataRigidityProof
import Langlands.Global.Factors.CuspidalInducingExponentRecoveryProof

/-! # Rigidity of normalized cuspidal inducing data and their exponents -/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- Match the full shifted classes by Jacquet–Shalika rigidity and recover the original
classes and exponents on each pair. -/
theorem normalizedCuspidalInducingDataRigidity :
    NormalizedCuspidalInducingDataRigidityStatement.{u, uQ} := by
  intro F _ _ _ r k k' m m' hm hm' T T' z z' P P' h h' S hT hT' hCommon
  obtain ⟨e, he⟩ := cuspidalInducingDataRigidity.{u, uQ} F r k k' m m' hm hm'
    (fun i => (T i).heckeDeterminantTwist (HeckeCharacter.normPower F (z i)))
    (fun j => (T' j).heckeDeterminantTwist (HeckeCharacter.normPower F (z' j)))
    P P' h h' S hCommon
  exact ⟨e, fun i => cuspidalInducingExponentRecovery.{u} F (m i) (m' (e i))
    (T i) (T' (e i)) (z i) (z' (e i)) (hT i) (hT' (e i)) (he i)⟩

end Langlands.Global
