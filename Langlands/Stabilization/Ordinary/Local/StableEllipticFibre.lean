import Langlands.Stabilization.Ordinary.Local.EllipticFibreAnnihilator

/-! # Stable and induced contributions invisible on stably null elliptic tests -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Localization of the intersection of the elliptic space and the stable kernel,
and its annihilator within the fibre. -/
def StableEllipticFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    (U : GermCentre X) (S : StableSource X),
    let V := vanishing X.tests (regularNear X.tests U.index {U.c})
    let K := stableKernel X.tests (sourceRows X S)
    V ⊔ (X.elliptic ⊓ K) = (V ⊔ X.elliptic) ⊓ (V ⊔ K) ∧
    ∀ {I : Type} [Finite I] {Y : I → SourceSpace F} (R : ∀ i, SourceLevi X (Y i)),
    X.LeviCover Y R → X.D.Coherent → ∀ laws : RowLaws.{0},
    U.distributions ⊓ (X.elliptic ⊓ K).dualAnnihilator =
      parabolicFibre U R laws.toDescentLaws ⊔ stableSourceOver X S (U.param.fibre U.c)

end Langlands.Stabilization.Ordinary.Local
