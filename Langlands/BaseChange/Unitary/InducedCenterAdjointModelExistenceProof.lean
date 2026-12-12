import Langlands.BaseChange.Unitary.InducedCenterAdjointModelExistence
import Langlands.BaseChange.Unitary.RationalBorelModelAdjointComparison
import Langlands.BaseChange.Unitary.RationalBorelModelAdjointRootModel
import Langlands.GroupScheme.Rational.MultipliableRelativeRootMultiplicityProof

/-! # The adjoint model for an unramified group with induced centre -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The induced centre gives the adjoint comparison with full rational root coordinates. -/
theorem inducedCenterAdjointModelExistence
    (M : RationalBorelModel k B) : InducedCenterAdjointModelExistence M := by
  intro h
  obtain ⟨Z, z, hZ, hz⟩ := h
  let D := M.integralAdjointPair
  let C := D.oppositeDirection
  let s := C.splitDirection
  let : TopologicalSpace D.Points := D.pointTopology
  obtain ⟨I, hI, ⟨iso⟩⟩ := s.maximalSplit.1.1
  let reindex : (I → ℤ) ≃+ (Fin (Nat.card I) → ℤ) :=
    { toEquiv := Equiv.arrowCongr (Finite.equivFin I) (Equiv.refl ℤ)
      map_add' := fun _ _ => rfl }
  let e := ((cocharacterLattice.congr (CommGroupScheme.isoOfGroupIso iso)).trans
    (splitTorus.cocharacterLatticeEquiv k I)).trans reindex
  exact ⟨D.Points, inferInstance, D.pointTopology, D.pointIsTopologicalGroup,
    D.pointLocallyCompact, D.pointBorel C, D.rationalModel C,
    (D.rationalModel C).torusCoordinates s.maximalSplitInTorus e, s.rootData e,
    D.nonempty_comparison C hZ hz, ⟨s.rationalRootModel multipliableRelativeRootMultiplicity e⟩⟩

end Langlands.BaseChange.Unitary.PrincipalSeries
