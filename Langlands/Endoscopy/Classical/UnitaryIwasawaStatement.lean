import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Endoscopy.Classical.ClassicalIwasawaStatement

/-! # Compact models for the standard p-adic unitary Jacquet cells -/

namespace Langlands.Endoscopy.QuasiSplitUnitary

open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- Every standard unitary parabolic has an Iwasawa compact open subgroup
containing its pinned Jacquet representative. -/
def UnitaryIwasawaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n),
    ∃ K : Subgroup (points F E b n),
      (jacquetCell F E b c).CompactModel (standardParabolic F E b c) K

end Langlands.Endoscopy.QuasiSplitUnitary
