import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Block valuations of the standard Levi subgroups of the full even orthogonal group

For the full isometry group `O_{2m+2}` (`ClassicalTits.Even.fullPoints m d`) and a standard
flag `s`, the standard Levi subgroup `fullM s` consists of the isometries `g` such that
`basis⁻¹ g basis` is block diagonal for the label shape of `stableFlag s`. The block
valuation of `g` is the vector of normalized orders of the determinants of these diagonal
blocks. It restricts to `evenOrthogonalBlockValuation` on `SO_{2m+2}` for the flag
`stableFlag s`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open SelfDualBlocks
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement stableFlag)
open scoped Langlands.PadicField.CanonicalLocalField

universe u

/-- The block valuation of the standard Levi subgroup `fullM s` of the flag `s` in
`fullPoints m d` (`O_{2m+2}`): the normalized orders of the determinants of the diagonal
blocks of `basis t⁻¹ g basis t`, `t = stableFlag s`, for the label shape of `t`. -/
def fullOrthogonalBlockValuation (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ} (s : EvenOrthogonal.StandardFlag m d) :
    (fullParabolic hf F s).M →*
      Multiplicative (Fin (shape (SplitBC.cutLabel .sp
        (EvenOrthogonal.MatrixModel.cells (stableFlag s)))).length → ℤ) :=
  BlockValuation.ofComap (shape (SplitBC.cutLabel .sp
      (EvenOrthogonal.MatrixModel.cells (stableFlag s))))
    (PadicField.canonicalTopologicalData F).ordUnits
    ((MulAut.conj (EvenOrthogonal.MatrixModel.basis (stableFlag s))⁻¹).toMonoidHom.comp
      (fullPoints m d).subtype)

end Langlands.Endoscopy.GenericIntertwining
