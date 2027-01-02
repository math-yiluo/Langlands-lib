import Langlands.Endoscopy.GenericIntertwining.AdjacentFace
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # The integral chamber cones for paired block flags -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ArthurNormalization EvenOrthogonal
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- The matrix cone conditions at each standard Levi of the p-adic split
symplectic, split odd special orthogonal and quasi-split unitary groups. -/
def PairedChamberConesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) {n : ℕ} (c : Cuts n),
    ChamberCones (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c).M (BC.frame F b n) (BC.level b c) ∧
    ∀ (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
      [IsScalarTower (Padic p) F.Carrier E.Carrier],
      ChamberCones (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M (Unitary.frame F E b n) (Unitary.level b c)

end Langlands.Endoscopy.GenericIntertwining
