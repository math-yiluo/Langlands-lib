import Langlands.Geometry.Building.Admissible.UnramifiedAdaptedLocusMetric
import Langlands.Geometry.Building.Admissible.UnramifiedAdaptedEmbeddingProof
import Langlands.Geometry.Building.Admissible.UnramifiedEmbeddingMetricStatement
import Langlands.Geometry.Metric.KPCompleteNPCGeodesicProof

/-! # The evaluation metric on admissible embeddings over the unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set unitInterval
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.Geometry.Metric.KP

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F G} (C : MaximalUnramified.BuildingData F H)
  [MetricSpace C.EnlargedBuilding]
  (hC : C.IsEnlargedRootMetric) (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)

include hC hnpc

/-- The distance between the values of two admissible maps is the same at every source point. -/
theorem dist_apply_eq_of_isAdmissibleEnlargedMap {f : G ⟶ H} (hf : IsClosedSubgroup f)
    {A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} {aG : A.toGrp ⟶ G}
    (haG : IsSplitComponent aG) {θ ψ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) (hψ : IsAdmissibleEnlargedMap B C f ψ)
    (x x' : B.EnlargedBuilding) : dist (θ x) (ψ x) = dist (θ x') (ψ x') := by
  obtain ⟨g, a, b, ha, hb⟩ := MaximalUnramified.commonApartments F G B x.1 x'.1
  let p : B.EnlargedApartment := (a, g⁻¹ • x.2)
  let q : B.EnlargedApartment := (b, g⁻¹ • x'.2)
  have hp : B.enlargedTranslatedApartmentMap g p = x := Prod.ext ha (smul_inv_smul _ _)
  have hq : B.enlargedTranslatedApartmentMap g q = x' := Prod.ext hb (smul_inv_smul _ _)
  obtain ⟨w, hw⟩ := B.enlargedTranslation_surjective haG (q -ᵥ p)
  have ht : B.enlargedTranslation w +ᵥ p = q := by rw [hw, vsub_vadd]
  have hj : IsSplitSubtorus (B.i ≫ (G.innerIso g).hom ≫ f) := by
    rw [show B.i ≫ (G.innerIso g).hom ≫ f = (B.i ≫ (G.innerIso g).hom) ≫ f from
      (Category.assoc _ _ _).symm]
    exact ((B.isMaximalSplitTorus.comp_iso (G.innerIso g)).isSplitSubtorus).comp hf
  have key (θ : B.EnlargedBuilding → C.EnlargedBuilding) (hθ : IsAdmissibleEnlargedMap B C f θ) :
      ∃ hy : θ x ∈ C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f),
        C.enlargedTorusTranslate w ⟨θ x, hy⟩ = θ x' := by
    obtain ⟨h, φ, hφ, α, hchart, haff⟩ := hθ.apartment g
    have hφ' : B.i ≫ (G.innerIso g).hom ≫ f =
        CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom := hφ
    have hx : C.enlargedTranslatedApartmentMap h (α p) = θ x := by
      rw [← hchart, hp]
    have hy : θ x ∈ C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f) :=
      ⟨h, φ, hφ', α p, hx⟩
    refine ⟨hy, ?_⟩
    rw [C.enlargedTorusTranslate_chart hC hnpc hφ' w ⟨θ x, hy⟩ hx, enlargedChartTranslate,
      ← haff, ht, ← hq, hchart]
  obtain ⟨hy₁, h₁⟩ := key θ hθ
  obtain ⟨hy₂, h₂⟩ := key ψ hψ
  rw [← h₁, ← h₂]
  exact ((C.isometry_enlargedTorusTranslate hC hnpc hj w).dist_eq ⟨θ x, hy₁⟩ ⟨ψ x, hy₂⟩).symm

end MaximalUnramified.BuildingData

/-- For maps into a metric space whose pointwise distances do not depend on the point,
evaluation at one point is uniform inducing for the uniformity of pointwise convergence. -/
private theorem isUniformInducing_eval_of_dist_eq {X Y : Type*} [MetricSpace Y]
    {p : (X → Y) → Prop} (x₀ : X)
    (hdist : ∀ (θ ψ : Subtype p) (x : X), dist (θ.val x) (ψ.val x) = dist (θ.val x₀) (ψ.val x₀)) :
    IsUniformInducing (fun θ : Subtype p => θ.val x₀) := by
  have key (x : X) : Filter.comap (fun q : Subtype p × Subtype p => (q.1.val x, q.2.val x))
      (uniformity Y) =
      Filter.comap (fun q : Subtype p × Subtype p => (q.1.val x₀, q.2.val x₀)) (uniformity Y) := by
    simp only [Metric.uniformity_eq_comap_nhds_zero, Filter.comap_comap]
    congr 1
    funext q
    exact hdist q.1 q.2 x
  constructor
  rw [uniformity_subtype, Pi.uniformity, Filter.comap_iInf]
  refine le_antisymm (le_iInf fun x => ?_) (iInf_le_of_le x₀ ?_)
  · rw [Filter.comap_comap]
    exact (key x).ge
  · rw [Filter.comap_comap]
    exact le_rfl

/-- The metric assertions follow from the adapted-embedding correspondence: evaluation at a
source point identifies the admissible maps with a closed, geodesic-containing adapted locus. -/
theorem unramifiedEmbeddingMetric_of_adaptedEmbedding
    (hadapt : UnramifiedAdaptedEmbeddingStatement.{u}) :
    UnramifiedEmbeddingMetricStatement.{u} := by
  intro F _ _ _ _ G H _ _ f hf B C A aG haG _ hC
  obtain ⟨hcomplete, hnpc⟩ := C.completeSpace_and_npc_of_isEnlargedRootMetric hC
  have hY (x : B.EnlargedBuilding) :=
    MaximalUnramified.BuildingData.closed_geodesic_adaptedPair C hC hnpc hf haG x
  refine ⟨fun x => hY x, ?_⟩
  obtain ⟨hgraph, hunique⟩ := hadapt F G H f hf B C A aG haG
  intro E
  let x₀ : B.EnlargedBuilding := B.enlargedTranslatedApartmentMap 1 (Classical.arbitrary _)
  let e : E → C.EnlargedBuilding := fun θ => θ.val x₀
  have hindep (θ ψ : E) (x : B.EnlargedBuilding) :
      dist (θ.val x) (ψ.val x) = dist (θ.val x₀) (ψ.val x₀) :=
    MaximalUnramified.BuildingData.dist_apply_eq_of_isAdmissibleEnlargedMap C hC hnpc hf haG
      θ.property ψ.property x x₀
  have he : Function.Injective e := by
    intro θ ψ h
    apply Subtype.ext
    exact (hunique x₀ (θ.val x₀) ((hgraph θ.val θ.property).2 x₀)).unique
      ⟨θ.property, rfl⟩ ⟨ψ.property, h.symm⟩
  have hmemY (θ : E) : e θ ∈ {y | IsAdaptedPair B C f aG x₀ y} := (hgraph θ.val θ.property).2 x₀
  have hrange : range e = {y | IsAdaptedPair B C f aG x₀ y} := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact hmemY θ
    · intro hy
      obtain ⟨θ, ⟨hθ, hθy⟩, -⟩ := hunique x₀ y hy
      exact ⟨⟨θ, hθ⟩, hθy⟩
  have hcomp : IsComplete (range e) := by
    rw [hrange]
    exact (hY x₀).1.isComplete
  let m : MetricSpace E := MetricSpace.induced e he inferInstance
  have hnpcE : IsNonpositivelyCurved E := by
    intro θ ψ
    obtain ⟨c, hc⟩ := isGeodesicSpace_of_complete_npc hnpc (e θ) (e ψ)
    have hmem : c ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ ∈ range e := by
      rw [hrange]
      exact (hY x₀).2 (hmemY θ) (hmemY ψ) c hc (mem_range_self _)
    obtain ⟨ρ, hρ⟩ := hmem
    refine ⟨ρ, fun z => ?_⟩
    have hmid := hc.isNPCMidpoint hnpc (e z)
    rw [← hρ] at hmid
    exact hmid
  have hdistE (θ ψ : E) (x : B.EnlargedBuilding) : dist θ ψ = dist (θ.val x) (ψ.val x) :=
    (hindep θ ψ x).symm
  refine ⟨m, ?_, hnpcE, hdistE⟩
  exact (completeSpace_iff_isComplete_range
    (isUniformInducing_eval_of_dist_eq (p := fun θ => IsAdmissibleEnlargedMap B C f θ) x₀
      hindep)).mpr hcomp

/-- KP Lemma 14.5.6 and the metric part of KP Proposition 14.7.1 over the maximal unramified
extension. -/
theorem unramifiedEmbeddingMetric : UnramifiedEmbeddingMetricStatement.{u} :=
  unramifiedEmbeddingMetric_of_adaptedEmbedding unramifiedAdaptedEmbedding

end Langlands.Geometry.Building
