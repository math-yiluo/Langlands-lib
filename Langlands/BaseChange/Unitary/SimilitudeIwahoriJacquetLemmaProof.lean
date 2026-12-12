import Langlands.BaseChange.Unitary.SimilitudeIwahoriJacquetLemmaStatement
import Langlands.BaseChange.Unitary.SimilitudeIwahoriContraction

/-!
# Proof of Jacquet's lemma for the standard Iwahori subgroup of a similitude model

`SimilitudeIwahoriJacquetLemmaStatement` follows from
`SimilitudeModel.PositiveElementaryParameter.fixedVectors_iwahori_ne_bot`.
-/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v w x

/-- **Jacquet's lemma for the standard Iwahori subgroup** of a similitude model. -/
theorem similitudeIwahoriJacquetLemma : SimilitudeIwahoriJacquetLemmaStatement.{u, v, w, x} :=
  by
  intro S _ _ _ _ n _ C π p hπ V _ _ ρ hρ K hK hne
  exact p.fixedVectors_iwahori_ne_bot hπ ρ hρ K hK hne

end Langlands.BaseChange.Unitary
