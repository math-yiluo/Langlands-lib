import Langlands.Ngo.Hitchin.ExtensionPresentationReductionProof
import Langlands.Ngo.Hitchin.BunSchemeDiagonalProof
import Langlands.Ngo.Hitchin.BunSpreadingProof
import Langlands.Ngo.Hitchin.BunReductionLiftingProof

/-! # Extension of smooth presentations of bundle stacks -/

universe u

namespace Langlands.Ngo.Hitchin

/-- A smooth surjection of structure groups with geometric lifting carries
a smooth surjective bundle presentation to one for the target group. -/
theorem extensionPresentation : ExtensionPresentationStatement.{u} :=
  extensionPresentationReduction.{u} bunSchemeDiagonal bunSpreading bunReductionLifting

end Langlands.Ngo.Hitchin
