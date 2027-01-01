import Langlands.Endoscopy.SimultaneousTransfer.DomainImage
import Langlands.Endoscopy.SimultaneousTransfer.SingularIndicators
import Langlands.Endoscopy.SimultaneousTransfer.LocalGrading

/-! # A criterion for simultaneous transfer using only elliptic existence -/
noncomputable section
universe u w z t
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (Z : LocalFamily.{u,w} F) (R : RowLaws.{u}) (C : Z.Compatible) (T : Z.TopExists)

/-- Regard any orbital class as a member of the elliptic domain when matches exist. -/
def toDomain : Z.X.tests.Q →ₗ[ℂ] Z.transferDomain :=
  (LinearMap.id : Z.X.tests.Q →ₗ[ℂ] Z.X.tests.Q).codRestrict Z.transferDomain
    (fun _ => (Z.transferDomain_eq_top_iff.mpr T).symm ▸ Submodule.mem_top)

theorem domainProjection_eq_transfer (x : Z.transferDomain) :
    Z.domainProjection R C x = Z.transfer R.toDescentLaws T x.val := by
  funext e
  exact (Z.domainTransfer_solves R C x e).unique ((Z.main e).determines R.toDescentLaws)
    (fun j => (Z.transfers R.toDescentLaws T e).eval_apply j x.val)

theorem topExists_of_nonarchimedean
    (h : NonarchimedeanStatement (Z.diagram R.toDescentLaws) (Z.rows R.toDescentLaws)) :
    Z.TopExists := by
  obtain ⟨S, hs, _⟩ := h
  apply Z.transferDomain_eq_top_iff.mp
  apply top_unique
  intro x _ e
  exact ⟨S x e, fun j => (hs e).eval_apply j x⟩

variable {Ω : Type z} [TopologicalSpace Ω]
  {π : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws) → Option Ω}

include C in
theorem transfer_cuspidal_of_local
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    (Z.diagram R.toDescentLaws).cuspidal.map (Z.transfer R.toDescentLaws T) =
      (Z.diagram R.toDescentLaws).cuspidalTarget := by
  rw [← Z.domainCusp_image R C h]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Z.toDomain T x, hx, Z.domainProjection_eq_transfer R C T _⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, (Z.domainProjection_eq_transfer R C T x).symm⟩

namespace Grading
variable {Z} (A : Z.Grading)

include C in
theorem transfer_injective (sep : A.SourceSeparation R) (hd : A.GenericDetection)
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws)) :
    Function.Injective (Z.transfer R.toDescentLaws T) := by
  intro x y hxy
  have he : Z.toDomain T x = Z.toDomain T y := by
    apply A.domainProjection_injective R C sep hd inv
    rw [Z.domainProjection_eq_transfer R C T, Z.domainProjection_eq_transfer R C T]
    exact hxy
  exact congrArg Subtype.val he

include C in
theorem transfer_range (hs : A.SourceLifting R) (ht : A.TargetLeading R)
    (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    LinearMap.range (Z.transfer R.toDescentLaws T) = (Z.diagram R.toDescentLaws).projected := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨Z.domainTransfer R C (Z.toDomain T x), Z.domainProjection_eq_transfer R C T _⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := A.domainTransfer_surjective R C hs ht hl h y
    exact ⟨x.val, (Z.domainProjection_eq_transfer R C T x).symm⟩

variable {U : Type t} [TopologicalSpace U] [ZeroDimensionalSpace U]
  {P : OrbitParameter Z.X.α U}

include T in
theorem sourceLifting_of_germs (fin : A.reps.Finite) (g : A.SourceGerms P) :
    A.SourceLifting R := by
  intro n a
  obtain ⟨x, hx, h⟩ := A.lift P R.toDescentLaws g fin n a
  exact ⟨Z.toDomain T x, hx, h⟩

include C in
/-- Only elliptic singular-source indicators occur in the criterion. -/
theorem nonarchimedean_iff_indicators (sep : A.SourceSeparation R) (hd : A.GenericDetection)
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    (fin : A.reps.Finite) (g : A.SourceGerms P) (ht : A.TargetLeading R) (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π)
    (var : ∀ e, (Z.main e).SliceVariation) :
    NonarchimedeanStatement (Z.diagram R.toDescentLaws) (Z.rows R.toDescentLaws) ↔
      ∀ e, LocalIndicators (Z.main e).singularSources (· ∈ (Z.main e).solvableTests) := by
  constructor
  · exact fun hh e => ((Z.main e).existsMatches_iff_indicators (var e)).mp
      (Z.topExists_of_nonarchimedean R hh e)
  intro hi
  have top : Z.TopExists := fun e => ((Z.main e).existsMatches_iff_indicators (var e)).mpr (hi e)
  have hs := A.sourceLifting_of_germs R top fin g
  exact ⟨Z.transfer R.toDescentLaws top, Z.transfers R.toDescentLaws top,
    Z.unique R.toDescentLaws top, A.transfer_injective R C top sep hd inv,
    A.transfer_range R C top hs ht hl h, Z.transfer_cuspidal_of_local R C top h⟩

end Grading
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
