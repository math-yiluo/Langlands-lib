import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation

/-! # Opposite block heights for unitary and even orthogonal groups -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even SelfDualBlocks EvenOrthogonal
open EvenOrthogonal.MatrixModel (cells)
open scoped Langlands.PadicField.CanonicalLocalField

universe u v

/-- Coordinate reversal negates the valuation of the corresponding Levi block,
including the block of label zero. The full orthogonal group uses its stable flag. -/
def ClassicalOppositeHeightsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    (∀ (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
      [Algebra.IsQuadraticExtension F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
      (b : SplitBC.Family) {n : ℕ} (c : Cuts n)
      (m : (QuasiSplitUnitary.standardParabolic F E b c).M) (x : SplitBC.Index b n),
      let H := (unitaryBlockValuation F E b c m).toAdd
      let j := (shape (SplitBC.cutLabel b c)).coordinateBlock
      H (j x.rev) = -H (j x)) ∧
    (∀ {n : ℕ} {d : F.Carrierˣ} (s : StandardFlag n d)
      (m : (MatrixModel.standardParabolic F s).M) (x : SplitBC.Index .sp (n + 1)),
      let H := (evenOrthogonalBlockValuation F s m).toAdd
      let j := (shape (SplitBC.cutLabel .sp (cells s))).coordinateBlock
      H (j x.rev) = -H (j x)) ∧
    (∀ (hf : FullParabolicStatement.{u}) {n : ℕ} {d : F.Carrierˣ} (s : StandardFlag n d)
      (m : (fullParabolic hf F s).M) (x : SplitBC.Index .sp (n + 1)),
      let H := (fullOrthogonalBlockValuation hf F s m).toAdd
      let j := (shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).coordinateBlock
      H (j x.rev) = -H (j x))

end Langlands.Endoscopy.GenericIntertwining
