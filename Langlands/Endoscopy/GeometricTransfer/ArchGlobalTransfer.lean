import Langlands.Endoscopy.GeometricTransfer.ArchGlobalSupport
import Langlands.Endoscopy.GeometricTransfer.ArchProblemSupport

/-! # Global geometric transfer for an archimedean matching problem -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean HaarLine
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w z
variable {F : Type u} [RCLike F]

/-- Semisimple parameters separating geometric classes measure exactly
finite projected orbit support. This also covers unrealized values. -/
theorem projectedGeom_eq_fibers {H : GroupScheme (Spec (CommRingCat.of F))} {θ : H ≅ H}
    (A : ArchOrbital.{v,w,z}) (π : A.X → rationalPoints H)
    (hH : IsConnectedReductive H) (hθ : FiniteGeometricOuterOrder θ)
    {Q : Type*} {p : rationalPoints H → Q} (hp : JordanParameter θ p)
    (he : ∀ x y, TwistedSemisimple θ x → TwistedSemisimple θ y →
      (geometricConjugate θ x y ↔ p x = p y)) :
    projectedGeom A θ π = A.geometric (fun c => (p ∘ π) ⁻¹' {c}) := by
  have hj := (jordanParameter_iff hH θ p).mp hp
  ext d
  constructor
  · intro hd
    obtain ⟨B, hB, hs, h⟩ := (mem_projectedGeom_iff A π hH hθ d).mp hd
    refine ⟨p '' B, hB.image _, A.supported_mono ?_ h⟩
    rw [overSemisimple_eq_preimage hH]
    intro y hy
    obtain ⟨b, hb, ht, hc⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨p b, mem_image_of_mem _ hb, ?_⟩
    change p (π y) = p b
    exact (hj _).trans ((he b _ (hs b hb) ht).mp (geometric_of_stable_chart hc)).symm
  · rintro ⟨B, hB, hd⟩
    have ho : FiniteOrbits (rationalTwist θ) (p ⁻¹' B) := by
      apply finiteOrbits_preimage _ hB
      intro c _
      rcases (p ⁻¹' {c}).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h]
        exact ⟨∅, finite_empty, fun _ hy => False.elim hy⟩
      · have hs := (jordanBase_spec hH θ x).1
        apply hp.finiteOrbits (geometricRepresentatives hH hθ _ hs)
        intro y hy
        rw [mem_geometricClass_iff, he _ _ hs hy, ← hj x]
        change p x = c at hx
        rw [hx, mem_singleton_iff, eq_comm]
    obtain ⟨R, hR, hc⟩ := ho
    refine ⟨R, hR, A.supported_mono ?_ hd⟩
    intro y hy
    obtain ⟨c, hc', h⟩ := mem_iUnion₂.mp hy
    change p (π y) = c at h
    obtain ⟨x, hx, e⟩ := hc (π y) (show p (π y) ∈ B from h.symm ▸ hc')
    exact mem_iUnion₂.mpr ⟨x, hx, e⟩

namespace SmoothProblem.Data
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {X : SmoothGroup F} {Y : SmoothTarget F} {U : Problem X Y} (D : Data U)

/-- The geometric dual on the source, with rational orbit support. -/
abbrev sourceGeom : Submodule ℂ (D.source.Q →L[ℂ] ℂ) :=
  projectedGeom D.source X.α id

/-- The geometric dual on the stable side, with support measured downstairs. -/
abbrev targetGeom (U : Problem X Y) : Submodule ℂ ((target U).Q →L[ℂ] ℂ) :=
  ArchIntegrals.stableGeom Y.S Y.J.V (auxConverges Y) (transversals U)

theorem comp_mem_all (d : targetGeom U) : d.val.comp D.transfer ∈ D.sourceGeom := by
  obtain ⟨n, C, h⟩ := GeometricNorm.exists_parameters U.N Y.E X.V Y.J.V U.D.reductive
    U.D.finiteOrder Y.E.innerDown.finiteGeometricOuterOrder
    (geometricRepresentatives U.D.reductive U.D.finiteOrder) Y.E.downstairs.isConnectedReductive
  have hs := (jordanBase_spec U.D.reductive X.α 1).1
  have hp := TwistedTrace.Coordinates.closed U.D.reductive U.D.finiteOrder hs
  let A := (h _ hp).some
  apply C.comp_geometric D.transfer D.isTransfer D.continuous D.dense
  have he : targetGeom U = (target U).geometric C.fiber :=
    projectedGeom_eq_fibers (target U) Y.E.project Y.E.downstairs.isConnectedReductive
      Y.E.innerDown.finiteGeometricOuterOrder A.target A.classes
  exact he ▸ d.property

/-- The transpose with fixed Haar measures and no support set chosen in advance. -/
def transposeAll : targetGeom U →ₗ[ℂ] D.sourceGeom where
  toFun d := ⟨d.val.comp D.transfer, D.comp_mem_all d⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

variable (dh : Measure (rationalPoints Y.H)) [dh.IsHaarMeasure]

/-- The transpose on geometric distributions tensored with the dual measure lines. -/
def transferAll : targetGeom U ⊗[ℂ] DualMes (rationalPoints Y.H) →ₗ[ℂ]
    D.sourceGeom ⊗[ℂ] DualMes (rationalPoints X.G) :=
  withDualMes (V := ↥D.sourceGeom) (W := ↥(targetGeom U)) U.D.dg dh D.transposeAll

theorem transferAll_pairing (d : targetGeom U ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : D.source.Q ⊗[ℂ] Mes (rationalPoints X.G)) :
    HaarLine.pairing (D := ↥D.sourceGeom) (V := D.source.Q) U.D.dg (D.source.pairMap D.sourceGeom)
      (D.transferAll dh d) f =
    HaarLine.pairing (D := ↥(targetGeom U)) (V := (target U).Q) dh
      ((target U).pairMap (targetGeom U)) d (Parameters.measuredTests D.transfer dh f) := by
  change (distCoord U.D.dg D.sourceGeom (D.transferAll dh d)).val (testCoord U.D.dg D.source.Q f) =
    (distCoord dh (targetGeom U) d).val
      (testCoord dh (target U).Q (withMes U.D.dg dh D.transfer.toLinearMap f))
  rw [transferAll, withDualMes_coord, withMes_coord]
  rfl

theorem transferAll_matches (d : targetGeom U ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : X.tests) (g : (aux Y.S Y.J.V).tests) (hg : U.matches f (toAux Y.S Y.J.V g)) :
    HaarLine.pairing (D := ↥D.sourceGeom) (V := D.source.Q) U.D.dg (D.source.pairMap D.sourceGeom)
      (D.transferAll dh d) (D.source.proj f ⊗ₜ[ℂ] vector U.D.dg) =
    (distCoord dh (targetGeom U) d).val ((target U).proj (twistDet U.N • g)) := by
  rw [D.transferAll_pairing]
  change (distCoord dh (targetGeom U) d).val
    (testCoord dh (target U).Q (withMes U.D.dg dh D.transfer.toLinearMap _)) = _
  rw [withMes_coord]
  simp only [ContinuousLinearMap.coe_coe]
  congr 1
  simp [testCoord]
  exact (D.graph f g).mp hg

variable {Idx : Type*} [Finite Idx] (p : Idx → rationalPoints (geometricGroup X.G))
  (hp : ∀ i, TwistedTrace.ClosedOrbit (geometricTwist X.α) (p i))

local notation "Src" => sourceOver U.D D.neutral X.V (converges U)
  (⋃ i, GeometricNorm.source X.α (p i))
local notation "Tgt" => stableOver Y.S Y.J.V (auxConverges Y) (transversals U)
  (⋃ i, GeometricNorm.target U.N (p i))

theorem le_targetGeom : Tgt ≤ targetGeom U := by
  let C := TraceClasses.iUnion Y.E.downstairs.isConnectedReductive
    Y.E.innerDown.finiteGeometricOuterOrder (fun i => GeometricNorm.targetClasses (p i)
      U.N U.D.finiteOrder Y.E.downstairs.isConnectedReductive Y.E.innerDown.finiteGeometricOuterOrder)
  obtain ⟨R, hR, hc⟩ := C.orbits.finiteOrbits
  intro d hd
  refine ⟨R, hR, (target U).supported_mono ?_ hd⟩
  intro y hy
  obtain ⟨x, hx, h⟩ := hc (Y.E.project y) hy
  exact mem_iUnion₂.mpr ⟨x, hx, h⟩

/-- The measured transpose restricts to the supported transfer on every finite
family of closed geometric source orbits. -/
theorem transferAll_restrict (d : Tgt ⊗[ℂ] DualMes (rationalPoints Y.H)) :
    D.transferAll dh (withDualMes (V := ↥(targetGeom U)) (W := ↥Tgt) dh dh
      (Submodule.inclusion (le_targetGeom (U := U) p)) d) =
    withDualMes (V := ↥D.sourceGeom) (W := ↥Src) U.D.dg U.D.dg
      (Submodule.inclusion (show Src ≤ D.sourceGeom from inf_le_left))
      (D.transferGeom p hp dh d) := by
  apply (distCoord U.D.dg D.sourceGeom).injective
  rw [transferAll, withDualMes_coord, withDualMes_coord, withDualMes_coord,
    transferGeom, GeometricNorm.transferGeom, withDualMes_coord]
  rfl

end SmoothProblem.Data
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
