import Langlands.Endoscopy.Weighted.DualCenterCoordinates
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex

/-! # Identity components of dual torus subgroups cut out by characters -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- Passing to the identity component saturates the character equations,
with finite index in the original group of solutions. -/
def DualNeutralAnnihilatorStatement (D : BasedDatum) : Prop :=
  ∀ S : AddSubgroup D.Y,
    dualNeutral D (latticeAnnihilator S) = latticeAnnihilator (latticeSaturation S) ∧
    (dualNeutral D (latticeAnnihilator S)).IsFiniteRelIndex (latticeAnnihilator S)

end Langlands.Endoscopy.Weighted
