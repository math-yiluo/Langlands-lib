import Langlands.Representation.CuspidalInduction.KPChart
import Langlands.LocalField.ValuativeInfinite
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

theorem central_normalizes {z : rationalPoints G} (hz : z ∈ Subgroup.center (rationalPoints G)) :
    IsNormalizingPoint D.i z (Iso.refl D.S) := by
  let _ : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  unfold IsNormalizingPoint
  change D.i ≫ (G.innerIso z).hom = 𝟙 _ ≫ D.i
  rw [Category.id_comp]
  apply Grp.hom_ext
  apply D.isMaximalSplitTorus.isSplitSubtorus.1.hom_ext_kpoints
  intro t
  rw [Grp.comp_hom_hom,← Category.assoc,comp_innerIso_hom,constantPoint_self,
    ← Subgroup.mem_center_iff.mp hz (t ≫ D.i.hom.hom),mul_inv_cancel_right]

theorem central_apartment {z : rationalPoints G} (hz : z ∈ Subgroup.center (rationalPoints G))
    (x : D.Apartment) : z • D.apartmentMap x = D.apartmentMap x := by
  let _ : Mono D.i.hom.hom.left := D.isMaximalSplitTorus.isSplitSubtorus.mono
  have nz := central_normalizes (D := D) hz
  let n : normalizerPoints D.i := ⟨z,_,nz⟩
  have eq : normalizingAut D.i n⁻¹ = (Iso.refl D.S).symm :=
    IsNormalizingPoint.unique D.i (isNormalizingPoint_normalizingAut D.i n⁻¹) nz.inv
  have fixed (a : characterLattice D.S) : weylAction D.i n⁻¹ a = a := by
    rw [weylAction_apply,eq]
    exact Category.id_comp a
  change n.val • D.apartmentMap x = _
  rw [D.normalizer_smul_apartmentMap]
  congr 1
  apply KPApartmentData.Apartment.ext
  rw [KPApartmentData.val_smul]
  ext a g
  rw [RootFunctionFamily.smul_apply,fixed a]
  have comm (b : rationalPoints G) : b * n.val = n.val * b := Subgroup.mem_center_iff.mp hz b
  rw [mul_assoc,comm g,inv_mul_cancel_left]

theorem center_fixes (D : ParahoricBuildingData G) (x : D.ReducedBuilding) :
    Subgroup.center (rationalPoints G) ≤ MulAction.stabilizer (rationalPoints G) x := by
  obtain ⟨g,y,rfl⟩ := D.exists_smul_apartmentMap x
  intro z hz
  apply MulAction.mem_stabilizer_iff.mpr
  rw [← mul_smul,← Subgroup.mem_center_iff.mp hz g,mul_smul,central_apartment hz]

end CuspidalInduction.RootMotion.Actual
