import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryDual
import Langlands.Endoscopy.GeometricTransfer.KDiagram

/-! # Gluing on real stable spaces with measure factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealStable
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

/-- A change of real auxiliary data with compatibility on measured orbits and
the torsor character law. -/
structure Identification (Y Z : RealStable) where
  glue : ArchIntegrals.Glue Y.S Z.S Y.W Z.W
  covers : glue.Covers
  equivariant : glue.Equivariant

namespace Identification
variable {Y Z R : RealStable} (A : Identification Y Z)

def tests : Y.SI ≃L[ℂ] Z.SI :=
  A.glue.stableEquiv Y.k Z.k Y.T Z.T A.covers A.equivariant

theorem proj (g : (ArchIntegrals.aux Y.S Y.W).tests) :
    A.tests (Y.orbital.proj g) = Z.orbital.proj (A.glue.tests g) := rfl

/-- Identify the two measure factors by the given Haar coordinates downstairs. -/
def measured : Y.measuredTests ≃ₗ[ℂ] Z.measuredTests :=
  Y.measuredCoord.trans (A.tests.toLinearEquiv.trans Z.measuredCoord.symm)

theorem measured_apply (f : Y.measuredTests) :
    Z.measuredCoord (A.measured f) = A.tests (Y.measuredCoord f) :=
  Z.measuredCoord.apply_symm_apply _

variable {U : Set Y.points} {V : Set Z.points} {W : Set R.points}
  (h : A.glue.Supports U V)

def dual (h : A.glue.Supports U V) : Z.stableOver V ≃ₗ[ℂ] Y.stableOver U :=
  A.glue.dual Y.k Z.k Y.T Z.T A.covers A.equivariant h

theorem dual_apply (d : Z.stableOver V) (x : Y.SI) :
    (A.dual h d).val x = d.val (A.tests x) := rfl

/-- Pullback including the dual Haar factors. -/
def pull (h : A.glue.Supports U V) : Z.measuredOver V ≃ₗ[ℂ] Y.measuredOver U :=
  (Z.distCoord V).trans ((A.dual h).trans (Y.distCoord U).symm)

theorem pull_apply (d : Z.measuredOver V) :
    Y.distCoord U (A.pull h d) = A.dual h (Z.distCoord V d) :=
  (Y.distCoord U).apply_symm_apply _

theorem pairing (d : Z.measuredOver V) (f : Y.measuredTests) :
    (Y.distCoord U (A.pull h d)).val (Y.measuredCoord f) =
      (Z.distCoord V d).val (Z.measuredCoord (A.measured f)) := by
  rw [A.pull_apply, A.dual_apply, A.measured_apply]

variable (B : Identification Z R) (C : Identification Y R)
  (hb : ∀ x, C.glue.base x = B.glue.base (A.glue.base x))
  (hw : ∀ p q r, A.glue.base (Y.E.project p) = Z.E.project q →
    B.glue.base (Z.E.project q) = R.E.project r →
      C.glue.weight p r = B.glue.weight q r * A.glue.weight p q)

include hb hw in
theorem tests_comp (x : Y.SI) : C.tests x = B.tests (A.tests x) := by
  obtain ⟨f, rfl⟩ := Y.orbital.proj_surjective x
  exact congrArg R.orbital.proj (A.glue.tests_comp B.glue C.glue hb hw f)

include hb hw in
theorem measured_comp (f : Y.measuredTests) : C.measured f = B.measured (A.measured f) := by
  apply R.measuredCoord.injective
  rw [C.measured_apply, B.measured_apply, A.measured_apply, A.tests_comp B C hb hw]

set_option maxHeartbeats 600000 in
include hb hw in
theorem pull_comp (h' : B.glue.Supports V W) (h'' : C.glue.Supports U W) (d : R.measuredOver W) :
    C.pull h'' d = A.pull h (B.pull h' d) := by
  apply (Y.distCoord U).injective
  rw [C.pull_apply, A.pull_apply, B.pull_apply]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (R.distCoord W d).val (A.tests_comp B C hb hw x)

variable (A' : Identification Y Z) (z : ℂˣ) (he : A'.glue.base = A.glue.base)
  (hs : ∀ p q, A.glue.base (Y.E.project p) = Z.E.project q →
    A'.glue.weight p q = z * A.glue.weight p q)

include he hs in
theorem tests_scalar (x : Y.SI) : A'.tests x = (z : ℂ) • A.tests x := by
  obtain ⟨f, rfl⟩ := Y.orbital.proj_surjective x
  change (ArchIntegrals.aux Y.S Y.W).tests at f
  rw [A'.proj, A.proj, A.glue.tests_scalar A'.glue z he hs]
  exact map_smul Z.orbital.proj (z : ℂ) (A.glue.tests f)

include he hs in
theorem measured_scalar (f : Y.measuredTests) :
    A'.measured f = (z : ℂ) • A.measured f := by
  apply Z.measuredCoord.injective
  rw [A'.measured_apply, map_smul, A.measured_apply, A.tests_scalar A' z he hs]

include he hs in
theorem pull_scalar (h' : A'.glue.Supports U V) (d : Z.measuredOver V) :
    A'.pull h' d = (z : ℂ) • A.pull h d := by
  apply (Y.distCoord U).injective
  rw [A'.pull_apply, map_smul, A.pull_apply]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (Z.distCoord V d).val (A'.tests x) = (z : ℂ) • (Z.distCoord V d).val (A.tests x)
  rw [A.tests_scalar A' z he hs, map_smul]

end Identification
end Langlands.Endoscopy.GeometricTransfer.RealStable
