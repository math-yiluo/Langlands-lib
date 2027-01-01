import Langlands.Stabilization.Local.EllipticMatrix
import Langlands.Stabilization.Local.CentreHeights

/-! # The lattice of central heights and its annihilator -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.CentralPeriods
open GroupScheme Endoscopy.SimultaneousTransfer Spectral EllipticPairing EllipticMatrix
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

def Statement : Prop :=
  CentreHeights.Statement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {t : Weighted.LocalTriplet G} (S : Family t) {E : Type} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (e : Weighted.HeightImage G.α ≃+ Λ),
    FullLattice Λ → centralLattice S e ∧
    ∃ K : AddSubgroup (RealTorus Λ), Finite K ∧
      ∀ k, k ∈ K ↔ ∀ z, phase (height S e z) k = 1

#check Statement

end Langlands.Stabilization.Local.CentralPeriods
