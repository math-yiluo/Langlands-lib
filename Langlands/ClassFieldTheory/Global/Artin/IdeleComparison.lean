import Langlands.Global.Adelic
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.MathlibComparison

/-! # Principal idèles in the two models of the idèle group -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global.Artin

open Langlands.Global

variable {K : Type*} [Field K] [NumberField K]

/-- The restricted product of unit groups as the units of the adele ring. -/
abbrev nyllIdeleEquiv : _root_.IdeleGroup K ≃* Ideles K :=
  _root_.IdeleGroup.equivAdeleRingUnits

/-- The comparison carries a principal idèle to the diagonal unit. -/
theorem nyllIdeleEquiv_principalIdele (x : Kˣ) :
    nyllIdeleEquiv (_root_.IdeleGroup.principalIdele K x) = diagonalUnits K x :=
  _root_.IdeleGroup.equivAdeleRingUnits_principalIdele K x

end Langlands.ClassFieldTheory.Global.Artin
