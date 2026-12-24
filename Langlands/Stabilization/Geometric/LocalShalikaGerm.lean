import Langlands.Stabilization.Geometric.LocalCentralCancellation
import Langlands.Stabilization.Local.Weighted.GermsStatement

/-! # The germ representative at a class from the ordinary Shalika laws -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

variable (A : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y)

/-- At a single class, the filter of regular indices near the class is the class filter. -/
theorem regularNear_singleton (c : Y) : regularNear A p {c} = classFilter p c := by
  rw [regularNear, nhdsSet_singleton]
  rfl

/-- The ordinary Shalika laws (MW II.2.1) at a class: the local dual is the space of
distributions supported on the class. -/
theorem geometricAt_classFilter (hL : OrdinaryShalikaLaws.{u,v,w}) (c : Y) :
    geometricAt A (classFilter p c) = supportedOn A p {c} := by
  rw [← regularNear_singleton]
  exact (hL A Y p {c} (Set.finite_singleton c)).1

/-- The ordinary Shalika laws (MW II.2.1) at a class: if the local quotient is finite
dimensional, the Shalika projection is a germ representative. -/
theorem isGerm_shalikaProjection (hL : OrdinaryShalikaLaws.{u,v,w}) (c : Y)
    [hfin : FiniteDimensional ℂ (LocalTests A (classFilter p c))] :
    IsGerm A (classFilter p c) (shalikaProjection A p {c}) := by
  obtain ⟨-, -, hrep, hgerm⟩ := hL A Y p {c} (Set.finite_singleton c)
  have : FiniteDimensional ℂ (LocalTests A (regularNear A p {c})) := by
    rw [regularNear_singleton]
    exact hfin
  have h := (hgerm.2 _ hrep).1
  rwa [regularNear_singleton] at h

/-- The family of Shalika projections at the single classes: the argument `g` of
`centralEpsilon_construction`. -/
def shalikaGerm (c : Y) : Dist A →ₗ[ℂ] Dist A :=
  shalikaProjection A p {c}

/-- The germ representatives at all classes, as used by `centralEpsilon_construction`, from the
ordinary Shalika laws and the finiteness of the local quotients. -/
theorem isGerm_shalikaGerm (hL : OrdinaryShalikaLaws.{u,v,w})
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests A (classFilter p c))) (c : Y) :
    IsGerm A (classFilter p c) (shalikaGerm A p c) :=
  haveI := hfin c
  isGerm_shalikaProjection A p hL c

end Langlands.Stabilization.Geometric
