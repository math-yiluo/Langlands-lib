import Langlands.Endoscopy.Classical.SplitBCChamberParabolic
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Chambers for a fixed standard Levi in the split symplectic and odd orthogonal groups -/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

/-- The parabolic decompositions with standard Levi `M_c` are exactly those obtained
by ordering its coordinate blocks with a self-dual label. The equality includes
the unipotent radicals used in the intertwining integrals. -/
def SplitBCChamberExhaustionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    (n : ℕ) (c : EvenOrthogonal.Cuts n),
    parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c).M =
      {Q | ∃ (lab : SplitBC.Index b n → ℤ) (h : SplitBC.IsChamberLabel c lab),
        Q = SplitBC.chamberParabolic F c lab h}

end Langlands.Endoscopy.GenericIntertwining
