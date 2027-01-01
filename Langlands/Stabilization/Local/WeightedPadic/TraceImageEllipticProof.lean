import Langlands.Stabilization.Local.WeightedPadic.TraceImageFinitenessProof
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveFinitenessProof

/-! # Elliptic finiteness and common central periods -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage

universe u

/-- Visible traces modulo proper induction are spanned by finitely many
tempered twist families whose representatives have common central periods. -/
theorem ellipticFiniteness : EllipticFinitenessStatement.{u} :=
  ellipticReduction.{u} Generation.primitiveFiniteness.{u}

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
