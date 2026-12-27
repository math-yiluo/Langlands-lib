import Langlands.Endoscopy.CoTempered.MixedAllSource
import Langlands.Endoscopy.Classification.LocalOrthogonalAubert
import Langlands.Endoscopy.Classification.ResidualTwists
import Langlands.Endoscopy.CoTempered.TerminalDeterminant

/-! # The geometric Aubert operators in the mixed comparison -/

namespace Langlands.Endoscopy.CoTempered.MixedAllOperators
open Langlands.Endoscopy.Classification Packet PacketTable
universe t v k i g r o u

/-- Supply the degree-zero action and the comparison of models using the same
geometric operators. Surjectivity is required only on positive even orthogonal
extension charts. -/
def AllOperatorsStatement : Prop :=
  TerminalDeterminantStatement.{t,v,k,i,g,max (u+1) r,o,0} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g (u+1) r,o} K}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : B.GeometricOperators.{t,v,k,i,g,r,o,u} F) (J : B.Duality),
    J = B.duality T.operators.models →
    (∀ H, B.C.kind H ≠ .evenO → (B.index H).degree = 0 → Subsingleton (B.Y.group H).X) →
    MixedAllSource.AtZero J ∧
    ((∀ H (he : B.C.kind H = .evenO) (hp : 0 < (B.index H).degree),
      Function.Surjective (T.extension H he hp).models.dual) →
      ∀ (y x : Key K) (hG : (B.P x).group = (B.P y).group),
        B.HasDetAction y → B.HasDetAction x →
        (B.C.kind (B.P y).group = .evenO → 0 < y.G.degree → (B.group y).haar.Regular) →
        MixedAllCommon.ModelsAt J T.operators.models y x hG)

end Langlands.Endoscopy.CoTempered.MixedAllOperators
