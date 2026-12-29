import Langlands.Endoscopy.SimultaneousTransfer.EllipticKernel
import Langlands.Endoscopy.SimultaneousTransfer.LocalGrading
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # The elliptic quotient at a semisimple parameter -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The induced part of a fibre. The parameter on a proper Levi is
the pullback of the ambient parameter. -/
noncomputable def parabolicFibre {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} (U : GermCentre X)
    {I : Type} {Y : I → SourceSpace F} (R : ∀ i, SourceLevi X (Y i)) (laws : DescentLaws.{0}) :
    Submodule ℂ (Dist X.tests) :=
  ⨆ i, (geometricAt (Y i).tests (regularNear (Y i).tests
    (sourceTests (Y i).d ((R i).parameter U.param.P)).index {U.c})).map
      ((R i).constant laws).dualMap

/-- A common clopen cut localizes the elliptic kernel of a finite Levi cover.
The dual equality describes precisely the ambiguity in elliptic testing. -/
def EllipticFibreAnnihilatorStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} (U : GermCentre X)
    {I : Type} [Finite I] {Y : I → SourceSpace F} (R : ∀ i, SourceLevi X (Y i)),
    X.LeviCover Y R → X.D.Coherent → ∀ laws : RowLaws.{0},
    (vanishing X.tests (regularNear X.tests U.index {U.c}) ⊔ X.elliptic =
      ⨅ i, (vanishing (Y i).tests (regularNear (Y i).tests
        (sourceTests (Y i).d ((R i).parameter U.param.P)).index {U.c})).comap
        ((R i).constant laws.toDescentLaws)) ∧
    U.distributions ⊓ X.elliptic.dualAnnihilator = parabolicFibre U R laws.toDescentLaws

end Langlands.Stabilization.Ordinary.Local
