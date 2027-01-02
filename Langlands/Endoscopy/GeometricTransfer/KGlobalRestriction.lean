import Langlands.Endoscopy.GeometricTransfer.KGlobalTransfer
import Langlands.Endoscopy.GeometricTransfer.KLocalSum

/-! # Restriction of geometric transfer to a stable semisimple class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital
variable {K : MW.KSpace} (C : Data K) (s : K.points)

abbrev measuredAt := ↥(atStableClass C s) ⊗[ℂ] DualMes C
abbrev coordAt : measuredAt C s ≃ₗ[ℂ] atStableClass C s := distCoord C ↥(atStableClass C s)

/-- Forget the prescribed semisimple support, retaining the common dual Haar line. -/
def includeAt : measuredAt C s →ₗ[ℂ] measuredGeom C :=
  (geomCoord C).symm.toLinearMap.comp ((Submodule.inclusion
    (show atStableClass C s ≤ geometric C from inf_le_left)).comp (coordAt C s).toLinearMap)

theorem includeAt_coord (d : measuredAt C s) :
    (geomCoord C (includeAt C s d)).val = (coordAt C s d).val := by
  unfold includeAt
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

theorem includeAt_injective : Function.Injective (includeAt C s) := by
  intro d e he
  apply (coordAt C s).injective
  apply Subtype.ext
  rw [← includeAt_coord, ← includeAt_coord, he]

end KOrbital

namespace KDiagram
open KOrbital
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {s : K.points}
  {U : ∀ e, Set (Z.upper e).points} {R : ∀ e i, (C i).Rows (Z.upper e).E}

/-- Charts for the stable source class and the same target set on all components.
No coordinates on distributions or Levi quotients are required. -/
abbrev SupportCharts (Z : KDiagram C) (s : K.points) (U : ∀ e, Set (Z.upper e).points)
    (R : ∀ e i, (C i).Rows (Z.upper e).E) :=
  ∀ e i, (C i).Fiber (R e i) (part (stableSemisimpleClass K s) i) (U e) (Z.upper e).W

abbrev FamilyOver (Z : KDiagram C) (U : ∀ e, Set (Z.upper e).points) :=
  ∀ e, (Z.upper e).measuredOver (U e)

namespace SupportCharts
variable (A : Z.SupportCharts s U R)

include A in
theorem finite_union (e : Z.E) : ∃ B : Set (Z.upper e).points, B.Finite ∧
    (∀ b ∈ B, TwistedSemisimple (Z.upper e).θ b) ∧
    U e = ⋃ b ∈ B, stableClassInChart (Z.upper e).θ b := by
  let _ := (C s.1).affine
  let _ := (C s.1).affineHom
  let _ := (C s.1).finiteType
  let _ := (C s.1).norm
  let _ := (C s.1).normedSpace
  let _ := (C s.1).charts
  let _ := (A e s.1).pn
  let _ := (A e s.1).ps
  let _ := (A e s.1).qn
  let _ := (A e s.1).qs
  obtain ⟨B, hB, hf, he⟩ := (A e s.1).fiber.finite_classes
  refine ⟨B, hf, fun b hb => ((he b).mp (hB hb)).1, ?_⟩
  ext t
  rw [he, mem_iUnion₂]
  constructor
  · rintro ⟨ht, b, hb, hc⟩
    exact ⟨b, hb, ht, hc⟩
  · rintro ⟨b, hb, ht, hc⟩
    exact ⟨ht, b, hb, hc⟩

include A in
theorem le_geometric (e : Z.E) : (Z.upper e).stableOver (U e) ≤ (Z.upper e).geometric := by
  obtain ⟨B, hB, hs, he⟩ := A.finite_union e
  rw [he]
  exact fun d hd => ((Z.upper e).mem_geometric d).mpr ⟨B, hB, hs, hd⟩

/-- Coordinatewise inclusion of the stable distributions with prescribed supports. -/
def includeFamily : Z.FamilyOver U →ₗ[ℂ] Z.GeometricFamily :=
  LinearMap.pi fun e => (Z.upper e).geomCoord.symm.toLinearMap.comp
    ((Submodule.inclusion (A.le_geometric e)).comp
      (((Z.upper e).distCoord (U e)).toLinearMap.comp (LinearMap.proj e)))

theorem includeFamily_coord (e : Z.E) (d : Z.FamilyOver U) :
    ((Z.upper e).geomCoord (A.includeFamily d e)).val = ((Z.upper e).distCoord (U e) (d e)).val := by
  unfold includeFamily
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem includeFamily_injective : Function.Injective A.includeFamily := by
  intro d f h
  funext e
  apply ((Z.upper e).distCoord (U e)).injective
  apply Subtype.ext
  rw [← A.includeFamily_coord e d, ← A.includeFamily_coord e f, h]

end SupportCharts

namespace RawMatches
variable (H : Z.RawMatches R) (A : Z.SupportCharts s U R)

/-- Component support data obtained from the common matching equations. -/
def classSupport (e : Z.E) (i : K.family.Index) : (C i).supportData
    (part (stableSemisimpleClass K s) i) (U e) ((H.transfer e).comp (inject C i)) :=
  (C i).supportOfFiber (R e i) _ _ (A e i) _
    (continuousTransferOfRaw_inject (Z.upper e).S (Z.upper e).W (Z.upper e).k
      (Z.upper e).T C (R e) (H.roots e) (H.raw e) (H.continuous e) (H.dense e) i)
    (Dense.mono (s₁ := KOrbital.regular C (R e)) (fun _ h => h i) (H.dense e))

/-- One summand of transfer at the prescribed stable class. -/
def individualAt (e : Z.E) : (Z.upper e).measuredOver (U e) →ₗ[ℂ] measuredAt C s :=
  KOrbital.transferGeom C (stableSemisimpleClass K s) (U e) (H.transfer e) (H.continuous e)
    (H.classSupport A e) (Z.upper e).dh

variable [Fintype Z.E]

/-- Supported transfer defined without choosing Taylor coefficient models. -/
def transferAt : Z.FamilyOver U →ₗ[ℂ] measuredAt C s :=
  ∑ e, (H.individualAt A e).comp (LinearMap.proj e)

theorem transferAt_pairing (d : Z.FamilyOver U) (x : MeasuredSource C) :
    geomPair C (includeAt C s (H.transferAt A d)) x =
      ∑ e, (Z.upper e).geomPair (A.includeFamily d e) (Z.measuredTests H.transfer x e) := by
  rw [transferAt, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (geomCoord C (includeAt C s (H.individualAt A e (d e)))).val (testCoord C (I C) x) =
    ((Z.upper e).geomCoord (A.includeFamily d e)).val
      ((Z.upper e).measuredCoord (Z.measuredTests H.transfer x e))
  rw [includeAt_coord, A.includeFamily_coord]
  exact transferGeom_pairing C (stableSemisimpleClass K s) (U e) (H.transfer e) (H.continuous e)
    (H.classSupport A e) (Z.upper e).dh (d e) x

theorem transferAll_restrict (d : Z.FamilyOver U) :
    H.transferAll (A.includeFamily d) = includeAt C s (H.transferAt A d) := by
  apply geomPair_ext
  intro x
  rw [H.transferAll_pairing, H.transferAt_pairing]

theorem ker_transferAt : LinearMap.ker (H.transferAt A) =
    (LinearMap.ker H.transferAll).comap A.includeFamily := by
  ext d
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, H.transferAll_restrict,
    ← (includeAt_injective C s).eq_iff, map_zero]

/-- The transpose computed with a local coefficient model gives the same map. -/
theorem transferAt_eq (F : Z.StableFibers s) (B : F.ClassCharts R) (d : F.MeasuredFamily) :
    H.transferAt (U := fun e => F.U (Z.top e)) B d =
      F.transferGeom H.transfer (H.matching F B) d := by
  let A' : Z.SupportCharts s (fun e => F.U (Z.top e)) R := B
  apply includeAt_injective
  apply geomPair_ext
  intro x
  rw [H.transferAt_pairing A']
  change _ = (geomCoord C (includeAt C s _)).val (testCoord C (I C) x)
  rw [includeAt_coord]
  refine Eq.trans ?_ (F.transferGeom_pairing H.transfer (H.matching F B) d x).symm
  refine Finset.sum_congr rfl fun e _ => ?_
  change ((Z.upper e).geomCoord (A'.includeFamily d e)).val
    ((Z.upper e).measuredCoord (Z.measuredTests H.transfer x e)) = _
  rw [A'.includeFamily_coord]
  rfl

end RawMatches
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
