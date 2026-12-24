import Langlands.Endoscopy.GeometricTransfer.KDiagram
import Langlands.Endoscopy.GeometricTransfer.Equations

/-! # Continuous reconstruction of the extended real transfer family -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)

abbrev EllipticTests := ∀ e, (Z.upper e).SI
abbrev ExtendedTests := ∀ i, (Z.stable i).SI
abbrev compatibleTests : Submodule ℂ Z.ExtendedTests := Z.diagram.simultaneous
abbrev projectedTests : Submodule ℂ Z.EllipticTests := Z.diagram.projected

set_option maxHeartbeats 1000000 in
/-- Evaluation through an occurrence of the given pair, including the identity
occurrences of elliptic data. -/
def occurrenceMap {i : Z.diagram.Plus} (a : Z.diagram.Occurrence i) :
    Z.EllipticTests →L[ℂ] (Z.stable i).SI where
  __ := Z.diagram.atPair a
  cont := by
    cases a with
    | top e => exact (continuous_apply e : Continuous (fun y : Z.EllipticTests => y e))
    | levi e r =>
      have h : Continuous (fun y : Z.EllipticTests => y e) := continuous_apply e
      have h' := (Z.restrict e r).continuous.comp h
      exact h'

/-- Choose one occurrence per pair. On compatible tuples the choice is immaterial. -/
def reconstruct (cov : Z.diagram.Covered) : Z.EllipticTests →L[ℂ] Z.ExtendedTests :=
  ContinuousLinearMap.pi fun i =>
    Z.occurrenceMap (Classical.choice (Z.diagram.occurrence_nonempty cov i))

variable (cov : Z.diagram.Covered)

theorem reconstruct_projection (x : Z.compatibleTests) :
    Z.reconstruct cov (Z.diagram.projection x) = x.val :=
  funext fun i => Z.diagram.atPair_projection x
    (Classical.choice (Z.diagram.occurrence_nonempty cov i))

theorem reconstruct_eq {y : Z.EllipticTests} (hy : y ∈ Z.projectedTests)
    {i : Z.Plus} (a : Z.diagram.Occurrence i) :
    Z.reconstruct cov y i = Z.occurrenceMap a y := by
  obtain ⟨x, rfl⟩ := hy
  rw [Z.reconstruct_projection cov x]
  exact (Z.diagram.atPair_projection x a).symm

theorem reconstruct_mem {y : Z.EllipticTests} (hy : y ∈ Z.projectedTests) :
    Z.reconstruct cov y ∈ Z.compatibleTests := by
  obtain ⟨x, rfl⟩ := hy
  rw [Z.reconstruct_projection cov x]
  exact x.property

theorem reconstruct_top {y : Z.EllipticTests} (hy : y ∈ Z.projectedTests) (e : Z.E) :
    Z.reconstruct cov y (Z.top e) = y e := by
  obtain ⟨x, rfl⟩ := hy
  rw [Z.reconstruct_projection cov x]
  rfl

/-- Forgetting the proper Levi entries gives a topological linear isomorphism
onto the projected subspace, with the two product subspace topologies. -/
def projectionEquiv (cov : Z.diagram.Covered) : Z.compatibleTests ≃L[ℂ] Z.projectedTests where
  toFun x := ⟨Z.diagram.projection x, x, rfl⟩
  invFun y := ⟨Z.reconstruct cov y.val, Z.reconstruct_mem cov y.property⟩
  left_inv x := Subtype.ext (Z.reconstruct_projection cov x)
  right_inv y := Subtype.ext (funext (Z.reconstruct_top cov y.property))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro e
    exact (continuous_apply (Z.top e) : Continuous (fun x : Z.ExtendedTests =>
      x (Z.top e))).comp continuous_subtype_val
  continuous_invFun := ((Z.reconstruct cov).continuous.comp continuous_subtype_val).subtype_mk _

theorem projectionEquiv_apply (x : Z.compatibleTests) :
    (Z.projectionEquiv cov x).val = Z.diagram.projection x := rfl

theorem projectionEquiv_symm_apply (y : Z.projectedTests) {i : Z.Plus}
    (a : Z.diagram.Occurrence i) :
    ((Z.projectionEquiv cov).symm y).val i = Z.occurrenceMap a y.val :=
  Z.reconstruct_eq cov y.property a

end Langlands.Endoscopy.GeometricTransfer.KDiagram
