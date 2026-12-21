import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.Classical.UnitaryJacquetCell

/-! # The chamber geometry of the parabolic subgroups of the p-adic classical groups

For the matrix models of `Sp_{2n}`, `SO_{2n+1}`, quasi-split `SO_{2m+2}` and
quasi-split unitary groups over a p-adic field, with their standard parabolic
subgroups, the root-hyperplane count `chamberDistance` is a chamber distance on
`P(M)` for every Levi subgroup `M`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- `ChamberGeometry` holds for the standard parabolic subgroups of the four matrix
models: `SplitBC.points b n F` (`Sp_{2n}` and `SO_{2n+1}`), indexed by cuts;
`EvenOrthogonal.MatrixModel.points m d` (quasi-split `SO_{2m+2}` of discriminant
`d`), indexed by standard flags; and `QuasiSplitUnitary.points F E b n` (the
quasi-split unitary group of size `SplitBC.size b n` for the quadratic extension
`E/F`), indexed by cuts. -/
def ClassicalChamberStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ),
      ChamberGeometry (fun c : EvenOrthogonal.Cuts n => SplitBC.standardParabolic (b := b) F c)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
      ChamberGeometry (fun s : EvenOrthogonal.StandardFlag m d =>
        EvenOrthogonal.MatrixModel.standardParabolic F s)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
      [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
      [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ),
      ChamberGeometry (fun c : EvenOrthogonal.Cuts n => QuasiSplitUnitary.standardParabolic F E b c))

end Langlands.Endoscopy.GenericIntertwining
