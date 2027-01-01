import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Representation.Jacquet.LocalizationExactnessStatement

/-! # Compact subgroups in the standard classical radicals -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even Jacquet.Localization
open scoped Langlands.PadicField.CanonicalLocalField

universe u v

/-- Every compact subset of a standard radical is contained in a compact
subgroup of that radical, including for full even orthogonal groups. -/
def ClassicalRadicalCompactStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n),
    IsLimitOfCompactSubgroups (SplitBC.standardParabolic (b := b) F c).N) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (s : EvenOrthogonal.StandardFlag m d),
    IsLimitOfCompactSubgroups (EvenOrthogonal.MatrixModel.standardParabolic F s).N) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n),
    IsLimitOfCompactSubgroups (QuasiSplitUnitary.standardParabolic F E b c).N) ∧
  (∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (s : EvenOrthogonal.StandardFlag m d),
    IsLimitOfCompactSubgroups (fullParabolic hf F s).N)

end Langlands.Endoscopy.GenericIntertwining
