import Langlands.Stabilization.Global.SimpleLevi
import Langlands.Endoscopy.SimultaneousTransfer.GeometricTransfer

/-! # Simple projection of a nonarchimedean geometric transfer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global

universe u w z x y r
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (Z : Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.{u,w} F) (e : Z.Ell)

/-- Symmetry on the auxiliary test itself, including its multiplier on lifts. -/
def FixedAuxiliary (f : (Z.upper e).E.testSpace (Z.upper e).S.χ) : Prop :=
  ∀ c ∈ (Z.sym (Z.top e)).members, ∀ p q,
    c.C.base ((Z.upper e).E.project p) = (Z.upper e).E.project q →
    f.val q = (c.C.weight p q : ℂ) * f.val p

/-- Test coordinates for the orbital maps on a slice. The linear map on
regular rows allows restriction of the indices and changes of measure. -/
def OrbitalPair.FromLocal {X : Type x} {Y : Type y} {R : Type r}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (B : OrbitalPair X Y R) : Prop :=
  ∃ (source : X →ₗ[ℂ] Z.X.tests.Test)
    (target : Y →ₗ[ℂ] (Z.upper e).E.testSpace (Z.upper e).S.χ)
    (res : ((Z.main e).rows.regular → ℂ) →ₗ[ℂ] (R → ℂ)),
    Function.Surjective source ∧ (∀ y, FixedAuxiliary Z e (target y)) ∧
    (∀ x, B.transfer x = res (fun j => (Z.main e).rows.row j (source x))) ∧
    ∀ y, B.stable y = res (fun j => (Z.upper e).tests.orbital j.val (target y))

/-- The range of the simple coordinate of geometric transfer and its
consequences for fixed auxiliary tests and local slices. -/
def SimpleFiniteStatement : Prop :=
  SimpleLeviStatement.{u,w} → SimpleCoordinateStatement.{u,u,w,0,0,0} →
  LeviSemisimpleDescentStatement.{u} → LocalRowComparisonStatement.{u,w} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {Z : Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.{u,w} F}
    {R : RowLaws.{u}} (C : Z.GeometricTransfer.{u,w,z} R)
    (e : Z.Ell), Z.SimpleGeometry e →
    LinearMap.range ((LinearMap.proj e).comp C.transfer) =
      (Z.diagram R.toDescentLaws).fixed (Z.top e) ∧
    (∀ g, FixedAuxiliary Z e g → ∃ f : Z.X.tests.Test, ∀ j : (Z.main e).rows.regular,
      (Z.main e).rows.row j f = (Z.upper e).tests.orbital j.val g) ∧
    ∀ {X : Type x} {Y : Type y} {I : Type r}
      [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      (B : OrbitalPair X Y I), B.FromLocal Z e → B.Lifts

end Langlands.Stabilization.Global
