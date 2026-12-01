import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarFormCochains
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarStructure

/-! # The scalar comparison map in degree-one de Rham cohomology -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)

local notation "f'" => scalarStructure f T
local notation "U'" => scalarAffineCover f T U

/-- The semilinear pullback of the two cochain components in total degree one. -/
def scalarTotalOne : C1 f U →ₛₗ[algebraMap R T] C1 f' U' where
  toFun z := (scalarPullFunctions f T U 1 z.1, scalarPullOneForms f T U 0 z.2)
  map_add' z w := Prod.ext (map_add (scalarPullFunctions f T U 1) z.1 w.1)
    (map_add (scalarPullOneForms f T U 0) z.2 w.2)
  map_smul' r z := Prod.ext ((scalarPullFunctions f T U 1).map_smulₛₗ r z.1)
    ((scalarPullOneForms f T U 0).map_smulₛₗ r z.2)

/-- The semilinear pullback of all three cochain components in total degree two. -/
def scalarTotalTwo : C2 f U →ₛₗ[algebraMap R T] C2 f' U' where
  toFun z := (scalarPullFunctions f T U 2 z.1, scalarPullOneForms f T U 1 z.2.1,
    scalarPullTwoForms f T U 0 z.2.2)
  map_add' z w := Prod.ext (map_add (scalarPullFunctions f T U 2) z.1 w.1)
    (Prod.ext (map_add (scalarPullOneForms f T U 1) z.2.1 w.2.1)
      (map_add (scalarPullTwoForms f T U 0) z.2.2 w.2.2))
  map_smul' r z := Prod.ext ((scalarPullFunctions f T U 2).map_smulₛₗ r z.1)
    (Prod.ext ((scalarPullOneForms f T U 1).map_smulₛₗ r z.2.1)
      ((scalarPullTwoForms f T U 0).map_smulₛₗ r z.2.2))

lemma scalarTotalOne_D0 (z : C0 f U) :
    scalarTotalOne f T U (D0 f U z) = D0 f' U' (scalarPullFunctions f T U 0 z) :=
  Prod.ext (scalarPullFunctions_cechD f T U 0 z) (scalarPullOneForms_exteriorD0 f T U 0 z)

lemma scalarTotalTwo_D1 (z : C1 f U) :
    scalarTotalTwo f T U (D1 f U z) = D1 f' U' (scalarTotalOne f T U z) := by
  apply Prod.ext
  · exact scalarPullFunctions_cechD f T U 1 z.1
  · apply Prod.ext
    · change scalarPullOneForms f T U 1
        (cechD U (oneForms f) 0 z.2 - cochainMap U (exteriorD0 f) 1 z.1) = _
      rw [map_sub, scalarPullOneForms_cechD, scalarPullOneForms_exteriorD0]
      rfl
    · exact scalarPullTwoForms_exteriorD1 f T U 0 z.2

/-- Pullback of degree-one total cocycles to scalar-extended charts. -/
def scalarDeRhamCocycle : cocycles f U →ₛₗ[algebraMap R T] cocycles f' U' :=
  ((scalarTotalOne f T U).comp (cocycles f U).subtype).codRestrict _ (fun z => by
    change D1 f' U' (scalarTotalOne f T U z.val) = 0
    rw [← scalarTotalTwo_D1, z.property, map_zero])

lemma scalarDeRhamCocycle_boundary (z : C0 f U) :
    scalarDeRhamCocycle f T U (boundaryMap f U z) = boundaryMap f' U' (scalarPullFunctions f T U 0 z) :=
  Subtype.ext (scalarTotalOne_D0 f T U z)

/-- Pullback of compatible closed forms on the scalar-extended charts. -/
def scalarPullClosedForms : closedForms f U →ₛₗ[algebraMap R T] closedForms f' U' :=
  ((scalarPullOneForms f T U 0).comp (closedForms f U).subtype).codRestrict _ (fun z => by
    have ha : cechD U (oneForms f) 0 z.val = 0 := z.property.1
    have hb : cochainMap U (exteriorD1 f) 0 z.val = 0 := z.property.2
    constructor
    · change cechD U' (oneForms f') 0 (scalarPullOneForms f T U 0 z.val) = 0
      rw [← scalarPullOneForms_cechD, ha, map_zero]
    · change cochainMap U' (exteriorD1 f') 0 (scalarPullOneForms f T U 0 z.val) = 0
      rw [← scalarPullTwoForms_exteriorD1, hb, map_zero])

@[simp]
lemma scalarPullClosedForms_val (z : closedForms f U) :
    (scalarPullClosedForms f T U z).val = scalarPullOneForms f T U 0 z.val := rfl

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- The semilinear degree-one de Rham map induced by scalar extension of the base. -/
def scalarPullbackH1 : H1 f U →ₛₗ[algebraMap R T] H1 f' U' :=
  (boundaries f U).liftQ ((boundaries f' U').mkQ.comp (scalarDeRhamCocycle f T U)) (by
    rintro _ ⟨z, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.comp_apply, scalarDeRhamCocycle_boundary, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self (boundaryMap f' U') _)

@[simp]
lemma scalarPullbackH1_class (z : cocycles f U) :
    scalarPullbackH1 f T U ((boundaries f U).mkQ z) =
      (boundaries f' U').mkQ (scalarDeRhamCocycle f T U z) := rfl

/-- Forgetting the one-form component commutes with the scalar comparison. -/
lemma scalarPullbackH1_toStructure (z : H1 f U) :
    toStructureH1 f' U' (scalarPullbackH1 f T U z) =
      scalarPullStructureH1 f T U (toStructureH1 f U z) := by
  obtain ⟨z, rfl⟩ := (boundaries f U).mkQ_surjective z
  rfl

/-- The class of a closed form reduces to the class of its scalar pullback. -/
lemma scalarPullbackH1_closedFormClass (z : closedForms f U) :
    scalarPullbackH1 f T U (closedFormClass f U z) =
      closedFormClass f' U' (scalarPullClosedForms f T U z) := by
  change (boundaries f' U').mkQ (scalarDeRhamCocycle f T U _) = (boundaries f' U').mkQ _
  apply congrArg ((boundaries f' U').mkQ)
  exact Subtype.ext (Prod.ext (map_zero (scalarPullFunctions f T U 1)) rfl)

/-- The scalar extension map on degree-one de Rham cohomology, linear over the new base. -/
def scalarDeRhamH1Map : T ⊗[R] H1 f U →ₗ[T] H1 f' U' := by
  let : Module R (H1 f' U') := Module.restrictScalars R T _
  let : IsScalarTower R T (H1 f' U') := IsScalarTower.restrictScalars R T _
  let p : H1 f U →ₗ[R] H1 f' U' :=
    { (scalarPullbackH1 f T U).toAddMonoidHom with map_smul' := (scalarPullbackH1 f T U).map_smulₛₗ }
  exact p.liftBaseChange T

@[simp]
lemma scalarDeRhamH1Map_tmul (t : T) (z : H1 f U) :
    scalarDeRhamH1Map f T U (t ⊗ₜ[R] z) = t • scalarPullbackH1 f T U z := rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
