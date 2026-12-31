import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.TangentSmoothness Langlands.AlgebraicGeometry.Picard
open scoped PointInstances
universe u
open private RegularSlice.near_image RegularSlice.split RegularSlice.chart
  RegularSlice.origin RegularSlice.eval from Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
namespace SemisimpleModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J}

/-- Scheme chart for twisted descent at `p`, translated on the right by `p⁻¹`. -/
def sliceMap {p : rationalPoints J} (m : SemisimpleModel φ p) : J.X ⊗ m.Z.X ⟶ J.X :=
  RegularSlice.chart (adjointAt φ p).hom m.i

theorem sliceMap_eval {p : rationalPoints J} (m : SemisimpleModel φ p)
    {U : Over (Spec (CommRingCat.of F))} (z : U ⟶ J.X ⊗ m.Z.X) :
    z ≫ m.sliceMap = (z ≫ fst J.X m.Z.X)⁻¹ * (z ≫ snd J.X m.Z.X ≫ m.i.hom.hom) *
      (z ≫ fst J.X m.Z.X ≫ (adjointAt φ p).hom.hom.hom) :=
  RegularSlice.eval _ _ _

variable [CharZero F]

private theorem slice_tangent [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : FiniteGeometricOuterOrder φ)
    {p : rationalPoints J} (m : SemisimpleModel φ p) :
    IsTangentSurjectiveAt (J.X ⊗ m.Z.X).hom J.X.hom m.sliceMap.left
      (lift (1 : rationalPoints J) (1 : rationalPoints m.Z)).left := by
  unfold sliceMap
  intro t ht
  rw [show _ ≫ (RegularSlice.chart (adjointAt φ p).hom m.i).left = _ from
    congrArg CommaMorphism.left (RegularSlice.origin (adjointAt φ p).hom m.i)] at ht
  let v := (Lie.kernelTangentEquiv J).symm ⟨t, ht⟩
  obtain ⟨x, y, hy, hxy⟩ := RegularSlice.split (adjointDifferential φ p)
    (m.semisimple.ker_displacement hJ hφ) (Additive.ofMul v)
  have hym : y ∈ LinearMap.range (Lie.targetMapLinear m.i F) := by
    rw [← SubgroupFunctor.lie_eq_range _ _ _ m.represents, SubgroupFunctor.mem_lie,
      mem_endomorphismFixedSubgroup]
    exact congrArg (fun z => z.toMul.val) (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)).symm
  obtain ⟨w, rfl⟩ := hym
  let a : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) (DualNumber F))) :=
    Over.homMk (dualNumberAugmentation F) dualNumberAugmentation_comp_dualNumberProjection
  let z := lift x.toMul.val w.toMul.val
  have hz : a ≫ z = lift (1 : rationalPoints J) (1 : rationalPoints m.Z) := by
    rw [comp_lift]
    congr 1
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv J x.toMul).property.2
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv m.Z w.toMul).property.2
  have he : z ≫ RegularSlice.chart (adjointAt φ p).hom m.i = v.val := by
    rw [RegularSlice.eval, lift_fst, lift_snd_assoc, lift_fst_assoc]
    exact congrArg (fun z => z.toMul.val) hxy
  exact ⟨z.left, ⟨Over.w z, congrArg CommaMorphism.left hz⟩, congrArg CommaMorphism.left he⟩

/-- A small piece of the twisted centralizer, translated by `p`, meets
all rational twisted classes sufficiently near `p`. -/
theorem near [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (hJ : IsConnectedReductive J) (hφ : FiniteGeometricOuterOrder φ)
    {p : rationalPoints J} (m : SemisimpleModel φ p)
    {U : Set (rationalPoints J)} (hU : U ∈ 𝓝 (1 : rationalPoints J)) :
    ∀ᶠ y in 𝓝 p, ∃ u ∈ U, u ∈ (rationalTwist φ).centralizer p ∧
      ∃ g, (rationalTwist φ).conj g (u * p) = y := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  let f := m.sliceMap
  let g := snd J.X m.Z.X ≫ m.i.hom.hom
  let x := lift (1 : rationalPoints J) (1 : rationalPoints m.Z)
  have : Smooth (J.X ⊗ m.Z.X).hom := smooth_tensor _ _ hJ.smooth m.smooth
  have ho : x ≫ f = 1 := RegularSlice.origin _ _
  have hg : x ≫ g = 1 := by rw [show x ≫ g = _ from lift_snd_assoc _ _ _, MonObj.one_comp]
  have h := RegularSlice.near_image f g x (slice_tangent hJ hφ m) U (by rwa [hg])
  rw [ho] at h
  have ht : Tendsto (fun y => y * p⁻¹) (𝓝 p) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun y : rationalPoints J => y * p⁻¹) from
        continuous_id.mul continuous_const).tendsto p
  filter_upwards [ht.eventually h] with y hy
  obtain ⟨z, hz, he⟩ := hy
  refine ⟨z ≫ g, hz, ?_, z ≫ fst J.X m.Z.X, ?_⟩
  · rw [← (schemeCentralizer J φ p m.Z m.i m.represents).1]
    exact ⟨z ≫ snd J.X m.Z.X, Category.assoc z (snd J.X m.Z.X) m.i.hom.hom⟩
  · apply mul_right_cancel (b := p⁻¹)
    change ((z ≫ fst _ _)⁻¹ * ((z ≫ g) * p) * ((z ≫ fst _ _) ≫ φ.hom.hom.hom)) * p⁻¹ = _
    unfold f at he
    rw [← he, sliceMap_eval, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc z (fst _ _) _,
      ← Category.assoc (z ≫ fst _ _) _ _, comp_innerIso_hom, constantPoint_self]
    simp only [g, mul_assoc]

end SemisimpleModel
end Langlands.Endoscopy.SimultaneousTransfer
