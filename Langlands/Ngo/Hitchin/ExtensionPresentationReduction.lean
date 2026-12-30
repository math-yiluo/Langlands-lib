import Langlands.Ngo.Hitchin.ExtensionPresentation
import Langlands.Ngo.Hitchin.BunSchemeDiagonal
import Langlands.Ngo.Hitchin.BunSpreading
import Langlands.Ngo.Hitchin.BunReductionLifting

/-! # Geometric inputs for extension of presentations of bundle stacks -/

universe u

namespace Langlands.Ngo.Hitchin

/-- The scheme diagonal, spreading of bundles and square-zero lifting of
reductions suffice to extend smooth presentations with geometric lifting. -/
def ExtensionPresentationReductionStatement : Prop :=
  BunSchemeDiagonalStatement.{u} → BunSpreadingStatement.{u} →
    BunReductionLiftingStatement.{u} → ExtensionPresentationStatement.{u}

end Langlands.Ngo.Hitchin
