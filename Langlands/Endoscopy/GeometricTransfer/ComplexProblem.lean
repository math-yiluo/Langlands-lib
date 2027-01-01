import Langlands.Endoscopy.GeometricTransfer.ArchStableOrbits
import Langlands.Endoscopy.GeometricTransfer.ArchProblemSupport

/-! # Stable support and localized transfer for a complex matching problem -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean HaarLine
open Langlands.GroupScheme.GaloisPointComparison
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X : SmoothGroup F} {Y : SmoothTarget F}
  (U : Problem X Y)

/-- All semisimple target points related to the chosen source point by the norm datum. -/
def corresponding (s : rationalPoints X.G) : Set (rationalPoints Y.H) :=
  {t | TwistedSemisimple Y.θ t ∧ U.N.Related t s}

/-- One system of smooth parameters for all semisimple source classes, with
(st1) in the source and in the comparison of target values. -/
structure StableParameters where
  n : ℕ
  chart : Parameters U.N Y.E X.V Y.J.V (Fin (TwistedTrace.coordinates U.D.reductive X.α).size → ℂ)
    (GeometricNorm.Space (TwistedTrace.coordinates Y.E.downstairs.isConnectedReductive Y.θ) n)
  fiber : ∀ s, TwistedSemisimple X.α s →
    chart.ClassFiber (stableClassInChart X.α s) (corresponding U s) (MW.StableInChart Y.θ)

variable [IsAlgClosed F]

/-- Over a complex field the geometric norm construction gives the stable fibers. -/
def complexParameters : StableParameters U := by
  apply Classical.choice
  obtain ⟨n, C, h⟩ := GeometricNorm.exists_parameters U.N Y.E X.V Y.J.V U.D.reductive
    U.D.finiteOrder Y.E.innerDown.finiteGeometricOuterOrder
    (geometricRepresentatives U.D.reductive U.D.finiteOrder) Y.E.downstairs.isConnectedReductive
  refine ⟨n, C, fun s hs => ?_⟩
  let p := baseChangeBasePoint (toAlgebraicClosure F) X.G s
  have hp : TwistedTrace.ClosedOrbit (geometricTwist X.α) p := by
    have e := TwistedTrace.Coordinates.closed U.D.reductive U.D.finiteOrder hs
    rw [rationalExtend_eq_baseChangeBasePoint] at e
    exact e
  let A := (h p hp).some
  refine ⟨A.value, A.source, A.target, ?_, A.target_iff, A.finite, ?_⟩
  · intro t
    change (TwistedSemisimple X.α t ∧ MW.StableInChart X.α s t) ↔ _
    rw [stable_chart_iff_of_isAlgClosed]
    exact A.source_iff t
  · intro t v ht hv
    exact stable_chart_iff_of_isAlgClosed.trans (A.classes t v ht hv)

variable (s : rationalPoints X.G) (hs : TwistedSemisimple X.α s)

include hs in
theorem finite_corresponding : ∃ R ⊆ corresponding U s, R.Finite ∧ ∀ t,
    t ∈ corresponding U s ↔ TwistedSemisimple Y.θ t ∧ ∃ r ∈ R, MW.StableInChart Y.θ r t :=
  ((complexParameters U).fiber s hs).finite_classes

omit [IsAlgClosed F] in
include hs in
theorem corresponding_iff (t : rationalPoints Y.H) : t ∈ corresponding U s ↔
    TwistedSemisimple Y.θ t ∧ ∃ x ∈ stableClassInChart X.α s, U.N.Related t x := by
  constructor
  · intro ht
    exact ⟨ht.1, s, ⟨hs, stable_chart_of_conj ⟨1, trivial,
      ((rationalTwist X.α).centralizer s).one_mem⟩⟩, ht.2⟩
  · rintro ⟨ht, x, hx, h⟩
    exact GeometricNorm.target_of_related U.N (baseChangeBasePoint (toAlgebraicClosure F) X.G s)
      ⟨hx.1, geometric_of_stable_chart hx.2⟩ ht h

namespace Data
variable {U} (D : Data U)
local notation "Src" => sourceOver U.D D.neutral X.V (converges U) (stableClassInChart X.α s)
local notation "Tgt" => stableOver Y.S Y.J.V (auxConverges Y) (transversals U) (corresponding U s)
local notation "O" => overSemisimple X.α (stableClassInChart X.α s)
local notation "R" => Y.E.project ⁻¹' overSemisimple Y.θ (corresponding U s)
local notation "A" => StableParameters.fiber (complexParameters U) s hs

include hs in
theorem complex_kernel : D.source.germKernel O ≤
    ((target U).germKernel R).comap D.transfer.toLinearMap := by
  have h := (complexParameters U).chart.transfer_kernel D.transfer D.isTransfer D.continuous D.dense
    (finite_singleton (A).value) (A).finite_image (A).maps
  rw [(A).source.preimage (A).source_mem, Set.preimage_comp, (A).target.preimage (A).target_mem] at h
  exact h

/-- The map on the closed local quotients. -/
def complexLocal : D.source.Local O →L[ℂ] (target U).Local R :=
  ArchOrbital.localMap D.transfer (D.complex_kernel s hs)

theorem complexLocal_apply (f : D.source.Q) :
    D.complexLocal s hs (D.source.localize O f) = (target U).localize R (D.transfer f) := rfl

variable (dh : Measure (rationalPoints Y.H)) [dh.IsHaarMeasure]

/-- Transfer for a single stable source class and its full corresponding target union. -/
def complexTransfer : Tgt ⊗[ℂ] DualMes (rationalPoints Y.H) →ₗ[ℂ]
    Src ⊗[ℂ] DualMes (rationalPoints X.G) :=
  (A).transferGeom D.transfer D.isTransfer D.continuous D.dense dh

theorem complexTransfer_pairing (d : Tgt ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : D.source.Q ⊗[ℂ] Mes (rationalPoints X.G)) :
    HaarLine.pairing (D := ↥Src) (V := D.source.Q) U.D.dg (D.source.pairMap Src)
      (D.complexTransfer s hs dh d) f =
    HaarLine.pairing (D := ↥Tgt) (V := (target U).Q) dh ((target U).pairMap Tgt)
      d (Parameters.measuredTests D.transfer dh f) :=
  (A).pairing D.transfer D.isTransfer D.continuous D.dense dh d f

/-- In Haar coordinates the measured map is the transpose on local quotients. -/
theorem complexTransfer_local (d : (target U).Local R →L[ℂ] ℂ) :
    (distCoord U.D.dg Src (D.complexTransfer s hs dh
      ((distCoord dh Tgt).symm ((target U).supportedEquiv R d)))).val =
    (D.source.supportedEquiv O (d.comp (D.complexLocal s hs))).val := by
  rw [complexTransfer, Parameters.ClassFiber.transferGeom, Parameters.measuredOver,
    withDualMes_coord, LinearEquiv.apply_symm_apply]
  rfl

end Data
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
