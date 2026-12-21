import Langlands.Endoscopy.Classical.TitsPathProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof
import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.TitsUnitaryClassificationProof

/-! # Products on standard Levis in split types B and C and quasi-split unitary groups -/

namespace Langlands.Endoscopy.ClassicalTits

open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

attribute [local instance] SplitBC.padic_charZero

/-- The pinned product law in the standard rational matrix models. -/
theorem application : ApplicationStatement.{u,v} := by
  constructor
  · intro p _ F b n c d e
    have hc := BC.geometry F b n c
    have hd := BC.geometry F b n d
    have he := BC.geometry F b n e
    exact Frame.path hc.1 hd.1.2.1 he.1.2.1 (hc.2.2 d) (hd.2.2 e) (hc.2.2 e)
      (BC.classification F b n c d) (BC.classification F b n d e) (BC.classification F b n c e)
  · intro p _ F E _ _ b n c d e
    have hc := Unitary.geometry F E b n c
    have hd := Unitary.geometry F E b n d
    have he := Unitary.geometry F E b n e
    exact Frame.path hc.1 hd.1.2.1 he.1.2.1 (hc.2.2 d) (hd.2.2 e) (hc.2.2 e)
      (Unitary.classification F E b n c d) (Unitary.classification F E b n d e)
      (Unitary.classification F E b n c e)

end Langlands.Endoscopy.ClassicalTits
