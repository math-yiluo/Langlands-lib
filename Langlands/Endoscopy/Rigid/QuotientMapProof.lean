import Langlands.Endoscopy.Rigid.QuotientMapAssembly
import Langlands.Endoscopy.Rigid.ClassMapProof

/-! # Kaletha, Proposition 3.6: `H¹(u → W, Z → G) → H¹(Γ, G/Z)`

`quotientMapStatement` proves `QuotientMapStatement`: it applies
`QuotientMap.quotientMapStatement_of_classMap'` to `classMapStatement` (Proposition 3.2). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

/-- **Kaletha, Proposition 3.6.** -/
theorem quotientMapStatement : QuotientMapStatement.{u} :=
  QuotientMap.quotientMapStatement_of_classMap' classMapStatement

end Langlands.Endoscopy.Rigid
