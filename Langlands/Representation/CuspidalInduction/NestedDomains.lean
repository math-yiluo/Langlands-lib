import Langlands.Representation.CuspidalInduction.LiftJoins
import Langlands.Representation.CuspidalInduction.ActualCoverGeometry

/-! Simultaneous domains for the two-stage radical. Move first along
the finer direction, then in the coarser direction. The second motion
preserves membership of the already included middle factors. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
open CuspidalInduction.Cover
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
open Langlands.GroupScheme.RealTorusSpace

theorem nested_pair (r : ℝ≥0) (v w : TranslationSpace D.i) :
    SectionAt.Paired (fun x => strict h x r)
      (positive D.i w ⊔ (positive D.i v ⊓ middle D.i w)) := by
  intro g hg a ha
  have norm : ∀ l ∈ positive D.i v ⊓ middle D.i w,
      MovesGroup l (positive D.i w) (positive D.i w) :=
    fun l hl => h.data.normalizes w l hl.2
  rw [sup_comm] at hg ha
  obtain ⟨b,hb,c,hc,rfl⟩ := product_of_normalizes norm hg
  obtain ⟨d,hd,e,he,rfl⟩ := product_of_normalizes norm ha
  let z := Classical.arbitrary D.Apartment
  obtain ⟨t,bt,dt⟩ := ((exhaust (Z h) z v r hb.1).and (exhaust (Z h) z v r hd.1)).exists
  let x := ray (P := D) z v t
  obtain ⟨s,cs,es⟩ := ((exhaust (Z h) x w r hc).and (exhaust (Z h) x w r he)).exists
  let y := ray (P := D) x w s
  have p : parallel (P := D) w (y -ᵥ x) := by
    rw [show y = s • w +ᵥ x from rfl,vadd_vsub]
    exact parallel_mul (P := D) w s
  have move := middle_strict h.data r p
  have bb : b ∈ middle D.i w ⊓ (Z h).moyPrasadPlus y r := by
    rw [← move]; exact ⟨hb.2,bt⟩
  have dd : d ∈ middle D.i w ⊓ (Z h).moyPrasadPlus y r := by
    rw [← move]; exact ⟨hd.2,dt⟩
  refine ⟨D.apartmentMap y,?_⟩
  simp only [chart]
  exact ⟨Subgroup.mul_mem _ bb.2 cs,Subgroup.mul_mem _ dd.2 es⟩

namespace Frame
variable {L : List ℝ≥0} (C : Frame D L)

theorem paired (r : ℝ≥0) (v : TranslationSpace D.i) :
    SectionAt.Paired (fun x => strict h x r) (C.subgroup (positive D.i v)) :=
  paired_move (positive_paired h r v) (stable_strict h r) (C.move _)

theorem nested_domains (r : ℝ≥0) (w : TranslationSpace D.i)
    {M : Subgroup (rationalPoints G)} (le : M ≤ C.subgroup (middle D.i w)) :
    JoinedPairs (fun x => strict h x r) C.up C.down
      (C.subgroup (positive D.i w)) (C.subgroup (positive D.i (-w))) M := by
  have pos := paired_move (nested_pair h r C.v w) (stable_strict h r)
    ((C.move _).sup ((C.move _).inf (C.move _)))
  have neg := paired_move (nested_pair h r (-C.v) (-w)) (stable_strict h r)
    ((C.move _).sup ((C.move _).inf (C.move _)))
  have eq : middle D.i (-w) = middle D.i w := by simp only [middle,zero_neg]
  rw [eq] at neg
  exact ⟨paired_sub pos (sup_le_sup le_rfl (inf_le_inf le_rfl le)),
    paired_sub neg (sup_le_sup le_rfl (inf_le_inf le_rfl le))⟩

end Frame
end CuspidalInduction.RootMotion.Actual
