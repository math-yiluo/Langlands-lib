import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarFunctionCochains
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The scalar comparison map in degree-one structure cohomology -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)

local notation "f'" => scalarStructure f T
local notation "U'" => scalarAffineCover f T U

/-- The pullback of a degree-one function cocycle to actual scalar-extended opens. -/
def scalarStructureCocycle : structureCocycles f U →ₛₗ[algebraMap R T] structureCocycles f' U' :=
  ((scalarPullFunctions f T U 1).comp (structureCocycles f U).subtype).codRestrict _ (fun z => by
    change cechD U' (functions f') 1 (scalarPullFunctions f T U 1 z.val) = 0
    rw [← scalarPullFunctions_cechD, z.property, map_zero])

@[simp]
lemma scalarStructureCocycle_val (z : structureCocycles f U) :
    (scalarStructureCocycle f T U z).val = scalarPullFunctions f T U 1 z.val := rfl

lemma scalarStructureCocycle_boundary (z : C0 f U) :
    scalarStructureCocycle f T U (structureBoundaryMap f U z) =
      structureBoundaryMap f' U' (scalarPullFunctions f T U 0 z) := by
  apply Subtype.ext
  exact scalarPullFunctions_cechD f T U 0 z

/-- The semilinear map on function cohomology induced by section pullback. -/
def scalarPullStructureH1 : structureH1 f U →ₛₗ[algebraMap R T] structureH1 f' U' :=
  (structureBoundaries f U).liftQ
    ((structureBoundaries f' U').mkQ.comp (scalarStructureCocycle f T U)) (by
      rintro _ ⟨z, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.comp_apply, scalarStructureCocycle_boundary, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self (structureBoundaryMap f' U') _)

@[simp]
lemma scalarPullStructureH1_class (z : structureCocycles f U) :
    scalarPullStructureH1 f T U ((structureBoundaries f U).mkQ z) =
      (structureBoundaries f' U').mkQ (scalarStructureCocycle f T U z) := rfl

/-- Linear extension of the scalar map on degree-one function cohomology. -/
def scalarStructureH1Map : T ⊗[R] structureH1 f U →ₗ[T] structureH1 f' U' := by
  let : Module R (structureH1 f' U') := Module.restrictScalars R T _
  let : IsScalarTower R T (structureH1 f' U') := IsScalarTower.restrictScalars R T _
  let p : structureH1 f U →ₗ[R] structureH1 f' U' :=
    { (scalarPullStructureH1 f T U).toAddMonoidHom with
      map_smul' := (scalarPullStructureH1 f T U).map_smulₛₗ }
  exact p.liftBaseChange T

@[simp]
lemma scalarStructureH1Map_tmul (t : T) (z : structureH1 f U) :
    scalarStructureH1Map f T U (t ⊗ₜ[R] z) = t • scalarPullStructureH1 f T U z := rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
