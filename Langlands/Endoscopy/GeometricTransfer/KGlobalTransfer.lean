import Langlands.Endoscopy.GeometricTransfer.ArchGlobalTransfer
import Langlands.Endoscopy.GeometricTransfer.KClassFiber
import Langlands.Endoscopy.GeometricTransfer.KStableOrbits

/-! # Global geometric transfer on real K-spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace RealStable
variable (Y : RealStable)

/-- Stable distributions with finite projected orbit support. -/
abbrev geometric := ArchIntegrals.stableGeom Y.S Y.W Y.k Y.T
abbrev measuredGeom := ↥Y.geometric ⊗[ℂ] HaarLine.DualMes Y.points
abbrev geomCoord : Y.measuredGeom ≃ₗ[ℂ] Y.geometric := HaarLine.distCoord Y.dh ↥Y.geometric

def geomPair : Y.measuredGeom →ₗ[ℂ] Module.Dual ℂ Y.measuredTests :=
  HaarLine.pairing (D := ↥Y.geometric) (V := Y.SI) Y.dh (Y.orbital.pairMap Y.geometric)

theorem mem_geometric (d : Y.SI →L[ℂ] ℂ) :
    d ∈ Y.geometric ↔ ∃ B : Set Y.points, B.Finite ∧ (∀ b ∈ B, TwistedSemisimple Y.θ b) ∧
      d ∈ Y.stableOver (⋃ b ∈ B, stableClassInChart Y.θ b) :=
  mem_projectedGeom_iff Y.orbital Y.E.project Y.E.downstairs.isConnectedReductive
    Y.E.innerDown.finiteGeometricOuterOrder d

end RealStable

namespace KOrbital
variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} (Y : RealStable)

/-- A component transfer carries projected finite orbit support into finite
rational orbit support. The norm parameters are constructed on this component. -/
theorem Component.comp_geometric (c : Component α) (r : c.Rows Y.E)
    (L : c.orbital.Q →L[ℂ] Y.SI)
    (ht : (Component.matching Y.S Y.W Y.k Y.T c r).IsTransfer L.toLinearMap)
    (hc : ∀ g, Continuous (fun p => stable Y.S Y.W Y.k Y.T p g))
    (hd : Dense (c.regular r)) (d : Y.geometric) :
    d.val.comp L ∈ c.orbital.geometric c.orbit := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  let := c.lie
  obtain ⟨n, P, h⟩ := GeometricNorm.exists_parameters r.N Y.E c.V Y.W c.D.reductive
    c.D.finiteOrder Y.E.innerDown.finiteGeometricOuterOrder
    (geometricRepresentatives c.D.reductive c.D.finiteOrder) Y.E.downstairs.isConnectedReductive
  have hs := (jordanBase_spec c.D.reductive α 1).1
  let A := (h _ (TwistedTrace.Coordinates.closed c.D.reductive c.D.finiteOrder hs)).some
  have he : Y.geometric = Y.orbital.geometric P.fiber :=
    projectedGeom_eq_fibers Y.orbital Y.E.project Y.E.downstairs.isConnectedReductive
      Y.E.innerDown.finiteGeometricOuterOrder A.target A.classes
  exact P.comp_geometric (M := c.M) (h := c.h) (k := Y.k) (T := Y.T) (R := r.R) (b := r.b)
    L ht hc hd (d := d.val) (he ▸ d.property)

variable {K : MW.KSpace} (C : Data K)

abbrev measuredGeom := ↥(geometric C) ⊗[ℂ] DualMes C
abbrev geomCoord : measuredGeom C ≃ₗ[ℂ] geometric C := distCoord C ↥(geometric C)

def geomPair : measuredGeom C →ₗ[ℂ] Module.Dual ℂ (I C ⊗[ℂ] Mes C) :=
  pairing C (D := ↥(geometric C)) (V := I C) ((invariant C).pairMap (geometric C))

theorem geomPair_ext {d e : measuredGeom C} (h : ∀ x, geomPair C d x = geomPair C e x) : d = e := by
  apply (geomCoord C).injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (testCoord C (I C)).surjective y
  exact h x

end KOrbital

namespace KDiagram
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E}

/-- The measured stable family before choosing a support class. -/
abbrev GeometricFamily (Z : KDiagram C) := ∀ e, (Z.upper e).measuredGeom

namespace RawMatches
variable (H : Z.RawMatches R)

theorem comp_geometric (e : Z.E) (d : (Z.upper e).geometric) :
    d.val.comp (H.transfer e) ∈ KOrbital.geometric C := by
  apply (KOrbital.mem_geometric C _).mpr
  intro i
  exact (C i).comp_geometric (Z.upper e) (R e i) ((H.transfer e).comp (KOrbital.inject C i))
    (KOrbital.continuousTransferOfRaw_inject (Z.upper e).S (Z.upper e).W (Z.upper e).k
      (Z.upper e).T C (R e) (H.roots e) (H.raw e) (H.continuous e) (H.dense e) i)
    (H.continuous e) (Dense.mono (s₁ := KOrbital.regular C (R e)) (fun _ h => h i) (H.dense e)) d

/-- Transpose from one elliptic datum in the chosen Haar coordinates. -/
def transposeAll (e : Z.E) : (Z.upper e).geometric →ₗ[ℂ] KOrbital.geometric C where
  toFun d := ⟨d.val.comp (H.transfer e), H.comp_geometric e d⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

/-- Transpose with dual Haar lines. The source uses the common K-space Haar line. -/
def individualAll (e : Z.E) : (Z.upper e).measuredGeom →ₗ[ℂ] KOrbital.measuredGeom C :=
  (KOrbital.geomCoord C).symm.toLinearMap.comp
    ((H.transposeAll e).comp (Z.upper e).geomCoord.toLinearMap)

theorem individualAll_pairing (e : Z.E) (d : (Z.upper e).measuredGeom) (x : MeasuredSource C) :
    KOrbital.geomPair C (H.individualAll e d) x =
      (Z.upper e).geomPair d (Z.measuredTests H.transfer x e) := by
  change (KOrbital.geomCoord C ((KOrbital.geomCoord C).symm
    (H.transposeAll e ((Z.upper e).geomCoord d)))).val (KOrbital.testCoord C (KOrbital.I C) x) =
    ((Z.upper e).geomCoord d).val ((Z.upper e).measuredCoord (Z.measuredTests H.transfer x e))
  rw [LinearEquiv.apply_symm_apply, Z.measuredTests_apply]
  rfl

variable [Fintype Z.E]

/-- The finite sum of the measured transposes. -/
def transferAll : Z.GeometricFamily →ₗ[ℂ] KOrbital.measuredGeom C :=
  ∑ e, (H.individualAll e).comp (LinearMap.proj e)

theorem transferAll_pairing (d : Z.GeometricFamily) (x : MeasuredSource C) :
    KOrbital.geomPair C (H.transferAll d) x =
      ∑ e, (Z.upper e).geomPair (d e) (Z.measuredTests H.transfer x e) := by
  rw [transferAll, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ => H.individualAll_pairing e (d e) x

theorem mem_ker_transferAll (d : Z.GeometricFamily) : d ∈ LinearMap.ker H.transferAll ↔
    ∀ x, ∑ e, (Z.upper e).geomPair (d e) (Z.measuredTests H.transfer x e) = 0 := by
  simp only [LinearMap.mem_ker, ← H.transferAll_pairing]
  constructor
  · intro hd x
    rw [hd, map_zero, LinearMap.zero_apply]
  · intro hd
    apply KOrbital.geomPair_ext
    intro x
    rw [hd, map_zero, LinearMap.zero_apply]

/-- Under the projected image theorem, the kernel is detected by testing
against the elliptic coordinates of all compatible extended families. -/
theorem mem_ker_of_image (covered : Z.diagram.Covered) (im : Z.MeasuredImage H.transfer)
    (d : Z.GeometricFamily) : d ∈ LinearMap.ker H.transferAll ↔
    ∀ x : Z.MeasuredExtended, Z.extendedCoord x ∈ Z.diagram.simultaneous →
      ∑ e, (Z.upper e).geomPair (d e) (x (Z.top e)) = 0 := by
  rw [H.mem_ker_transferAll]
  constructor
  · intro hd x hx
    let y : Z.MeasuredElliptic := fun e => x (Z.top e)
    have hy : Z.ellipticCoord y ∈ Z.diagram.projected := ⟨⟨_, hx⟩, rfl⟩
    obtain ⟨f, hf⟩ := (im.2.1 y).mpr ((Z.projected_iff covered y).mp hy)
    exact (show ∑ e, (Z.upper e).geomPair (d e) (y e) = 0 by rw [← hf]; exact hd f)
  · intro hd f
    obtain ⟨x, ⟨hx, he⟩, -⟩ := (im.2.1 _).mp (LinearMap.mem_range_self _ f)
    exact (Finset.sum_congr rfl fun e _ => congrArg ((Z.upper e).geomPair (d e)) (he e).symm).trans
      (hd x hx)

end RawMatches
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
