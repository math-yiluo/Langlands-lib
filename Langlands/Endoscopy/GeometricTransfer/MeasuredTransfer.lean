import Langlands.Endoscopy.GeometricTransfer.FiniteSum
import Langlands.Analysis.Local.HaarLine

/-! # Transfer with the Haar line and its dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped TensorProduct
namespace Langlands.Endoscopy.GeometricTransfer

open HaarLine Module

section
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (m : Measure G) (n : Measure H) [m.IsHaarMeasure] [n.IsHaarMeasure]

/-- A test map written on the tensor products with the two measure lines. -/
def withMes (L : V →ₗ[ℂ] W) : V ⊗[ℂ] Mes G →ₗ[ℂ] W ⊗[ℂ] Mes H :=
  (testCoord n W).symm.toLinearMap.comp (L.comp (testCoord m V).toLinearMap)

theorem withMes_coord (L : V →ₗ[ℂ] W) (x : V ⊗[ℂ] Mes G) :
    testCoord n W (withMes m n L x) = L (testCoord m V x) :=
  (testCoord n W).apply_symm_apply _

theorem withMes_vector (L : V →ₗ[ℂ] W) (x : V) :
    withMes m n L (x ⊗ₜ[ℂ] vector m) = L x ⊗ₜ[ℂ] vector n := by
  apply (testCoord n W).injective
  rw [withMes_coord]
  simp [testCoord]

/-- A distribution map with the contragredient measure factors. -/
def withDualMes (R : W →ₗ[ℂ] V) : W ⊗[ℂ] DualMes H →ₗ[ℂ] V ⊗[ℂ] DualMes G :=
  (distCoord m V).symm.toLinearMap.comp (R.comp (distCoord n W).toLinearMap)

theorem withDualMes_coord (R : W →ₗ[ℂ] V) (d : W ⊗[ℂ] DualMes H) :
    distCoord m V (withDualMes m n R d) = R (distCoord n W d) :=
  (distCoord m V).apply_symm_apply _

private theorem dual_normalization : dualCoord m (covector m) = 1 := by
  change coord m (vector m) = 1
  simp

theorem withDualMes_covector (R : W →ₗ[ℂ] V) (d : W) :
    withDualMes m n R (d ⊗ₜ[ℂ] covector n) = R d ⊗ₜ[ℂ] covector m := by
  apply (distCoord m V).injective
  rw [withDualMes_coord]
  simp [distCoord, dual_normalization]

theorem pairing_transpose {D : Submodule ℂ (Dual ℂ V)} {E : Submodule ℂ (Dual ℂ W)}
    (L : V →ₗ[ℂ] W) (R : E →ₗ[ℂ] D) (h : ∀ d, (R d).val = L.dualMap d.val)
    (d : E ⊗[ℂ] DualMes H) (x : V ⊗[ℂ] Mes G) :
    pairing m D.subtype (withDualMes m n R d) x =
      pairing n E.subtype d (withMes m n L x) := by
  change (distCoord m D (withDualMes m n R d)).val (testCoord m V x) =
    (distCoord n E d).val (testCoord n W (withMes m n L x))
  rw [withDualMes_coord, h, withMes_coord]
  rfl

end
end Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters
open GeometricTransfer HaarLine Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
    {T : Type z} [TopologicalSpace T] [T2Space T] [ZeroDimensionalSpace T]
    (P : Z.GeometricParameters T) (laws : DescentLaws.{u})
    {L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L) (ho : P.OrbitConditions)

/-- The measured map on the orbital quotients for one elliptic datum. -/
def measuredTests (L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic) (e : Z.Ell) :
    Z.X.tests.Q ⊗[ℂ] Mes (rationalPoints Z.X.G) →ₗ[ℂ]
      (Z.upper e).tests.Q ⊗[ℂ] Mes (rationalPoints (Z.upper e).H) :=
  withMes Z.X.D.dg (Z.upper e).S.dg ((LinearMap.proj e).comp L)

/-- The dual measure line of an auxiliary datum uses the group downstairs. -/
def measuredTransfer (e : Z.Ell) :
    stableGeom (Z.upper e) ⊗[ℂ] DualMes (rationalPoints (Z.upper e).H) →ₗ[ℂ]
      sourceGeom Z.X ⊗[ℂ] DualMes (rationalPoints Z.X.G) :=
  withDualMes Z.X.D.dg (Z.upper e).S.dg (P.transfer laws hL ho e)

theorem measuredTransfer_pairing (e : Z.Ell)
    (d : stableGeom (Z.upper e) ⊗[ℂ] DualMes (rationalPoints (Z.upper e).H))
    (x : Z.X.tests.Q ⊗[ℂ] Mes (rationalPoints Z.X.G)) :
    pairing Z.X.D.dg (sourceGeom Z.X).subtype (P.measuredTransfer laws hL ho e d) x =
      pairing (Z.upper e).S.dg (stableGeom (Z.upper e)).subtype d
        (measuredTests laws L e x) :=
  pairing_transpose Z.X.D.dg (Z.upper e).S.dg ((LinearMap.proj e).comp L)
    (P.transfer laws hL ho e) (fun _ => rfl) d x

variable [Fintype Z.Ell]

def measuredSum :
    (∀ e, stableGeom (Z.upper e) ⊗[ℂ] DualMes (rationalPoints (Z.upper e).H)) →ₗ[ℂ]
      sourceGeom Z.X ⊗[ℂ] DualMes (rationalPoints Z.X.G) :=
  ∑ e : Z.Ell, (P.measuredTransfer laws hL ho e).comp (LinearMap.proj e)

theorem measuredSum_coord (d : ∀ e, stableGeom (Z.upper e) ⊗[ℂ]
    DualMes (rationalPoints (Z.upper e).H)) :
    distCoord Z.X.D.dg _ (P.measuredSum laws hL ho d) =
      P.geometricSum laws hL ho (fun e => distCoord (Z.upper e).S.dg _ (d e)) := by
  rw [measuredSum, LinearMap.sum_apply, map_sum, geometricSum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ =>
    withDualMes_coord Z.X.D.dg (Z.upper e).S.dg (P.transfer laws hL ho e) (d e)

theorem measuredSum_surjective (inj : Function.Injective L) :
    Function.Surjective (P.measuredSum laws hL ho) := by
  intro d
  obtain ⟨a, ha⟩ := P.geometricSum_surjective laws hL ho inj (distCoord Z.X.D.dg _ d)
  refine ⟨fun e => (distCoord (Z.upper e).S.dg _).symm (a e), ?_⟩
  apply (distCoord Z.X.D.dg _).injective
  rw [P.measuredSum_coord]
  simpa only [LinearEquiv.apply_symm_apply] using ha

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters
