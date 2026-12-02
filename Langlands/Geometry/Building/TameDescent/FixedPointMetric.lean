import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.GaloisCohomology.Local.Arithmetic.Extension
import Langlands.GroupScheme.Rational.ScalarExtensionTopology

/-! # The induced metric on a building identified with fixed points -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

private theorem eq_of_metricMidpoint {X : Type*} [MetricSpace X] {x y m z : X}
    (hm : IsNPCMidpoint x y m)
    (hx : dist x z = dist x y / 2) (hy : dist y z = dist x y / 2) :
    z = m := by
  have h := hm z
  rw [hx, hy] at h
  have hz : dist m z = 0 := by
    by_contra hn
    have hp : 0 < dist m z := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
    nlinarith [sq_pos_of_pos hp]
  exact (dist_eq_zero.mp hz).symm

namespace ValuationBuildingData.MetricRealization

variable {F L : Type u}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {C : ValuationBuildingData H}

private local instance sourceAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
private local instance targetAffine : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance : TopologicalSpace (rationalPoints H) := rationalPointTopology L H.X

/-- Transport a metric realization to an equivariant embedding whose image consists of
the common fixed points of a family of isometries. -/
def pullbackFixedPoints (R : C.MetricRealization)
    (φ : rationalPoints G → rationalPoints H) (hφ : Continuous φ)
    (emb : B.ReducedBuilding → C.ReducedBuilding) (he : Function.Injective emb)
    (hsmul : ∀ g x, emb (g • x) = φ g • emb x)
    {Γ : Type v} (ρ : Γ → C.ReducedBuilding → C.ReducedBuilding)
    (hρ : ∀ σ, letI := R.metric; Isometry (ρ σ))
    (hrange : Set.range emb = {z | ∀ σ, ρ σ z = z}) :
    B.MetricRealization := by
  letI := R.metric
  letI := R.complete
  letI := R.isometric
  letI : MetricSpace B.ReducedBuilding := MetricSpace.induced emb he R.metric
  have hi : Isometry emb := Isometry.of_dist_eq fun _ _ => rfl
  have hclosed : IsClosed (Set.range emb) := by
    rw [hrange, show {z | ∀ σ, ρ σ z = z} = ⋂ σ, {z | ρ σ z = z} by ext; simp]
    exact isClosed_iInter fun σ => isClosed_eq (hρ σ).continuous continuous_id
  letI : CompleteSpace B.ReducedBuilding :=
    hi.isUniformInducing.completeSpace hclosed.isComplete
  refine
    { nonpositivelyCurved := ?_
      isometric := ⟨fun g => Isometry.of_dist_eq fun x y => ?_⟩
      continuous_orbit := ?_ }
  · intro x y
    obtain ⟨m, hm⟩ := R.nonpositivelyCurved (emb x) (emb y)
    have hx : ∀ σ, ρ σ (emb x) = emb x :=
      (hrange ▸ Set.mem_range_self x : emb x ∈ {z | ∀ σ, ρ σ z = z})
    have hy : ∀ σ, ρ σ (emb y) = emb y :=
      (hrange ▸ Set.mem_range_self y : emb y ∈ {z | ∀ σ, ρ σ z = z})
    have hfixed : ∀ σ, ρ σ m = m := by
      intro σ
      refine eq_of_metricMidpoint hm ?_ ?_
      · rw [← hx σ, (hρ σ).dist_eq, hm.dist_left, hx σ]
      · rw [← hy σ, (hρ σ).dist_eq, hm.dist_right, hy σ]
    obtain ⟨z, hz⟩ : m ∈ Set.range emb := hrange.symm ▸ hfixed
    refine ⟨z, fun w => ?_⟩
    change 2 * dist (emb z) (emb w) ^ 2 + (1 / 2) * dist (emb x) (emb y) ^ 2 ≤
      dist (emb x) (emb w) ^ 2 + dist (emb y) (emb w) ^ 2
    rw [hz]
    exact hm (emb w)
  · change dist (emb (g • x)) (emb (g • y)) = dist (emb x) (emb y)
    rw [hsmul, hsmul, (isometry_smul C.ReducedBuilding (φ g)).dist_eq]
  · intro x
    apply hi.isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def, hsmul] using
      (R.continuous_orbit (emb x)).comp hφ

/-- The distance of the induced metric is the distance between the images. -/
theorem pullbackFixedPoints_dist (R : C.MetricRealization)
    (φ : rationalPoints G → rationalPoints H) (hφ : Continuous φ)
    (emb : B.ReducedBuilding → C.ReducedBuilding) (he : Function.Injective emb)
    (hsmul : ∀ g x, emb (g • x) = φ g • emb x)
    {Γ : Type v} (ρ : Γ → C.ReducedBuilding → C.ReducedBuilding)
    (hρ : ∀ σ, letI := R.metric; Isometry (ρ σ))
    (hrange : Set.range emb = {z | ∀ σ, ρ σ z = z})
    (x y : B.ReducedBuilding) :
    (letI := (R.pullbackFixedPoints φ hφ emb he hsmul ρ hρ hrange).metric; dist x y) =
      (letI := R.metric; dist (emb x) (emb y)) := rfl

end ValuationBuildingData.MetricRealization

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u}) (F L : Type u)
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)

/-- An equivariant identification of the building with the fixed set pulls back any invariant
upstairs realization along the given identification. -/
theorem hasTameMetricComparison_of_fixedPoints
    (ρ : (L ≃ₐ[F] L) →* Equiv.Perm (𝔅.baseChangeBuilding F L G hG))
    (emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F L G hG)
    (he : Function.Injective emb)
    (hsmul : ∀ g x, emb (g • x) = rationalExtend F L G g • emb x)
    (hrange : Set.range emb = {z | ∀ σ, ρ σ z = z})
    (hmetric : ∃ R : (𝔅.baseChangeBuildingData F L G hG).MetricRealization,
      ∀ σ, letI := R.metric; Isometry (ρ σ)) :
    𝔅.HasTameMetricComparison F L G hG ρ emb := by
  refine ⟨hmetric, fun R hρ => ?_⟩
  let hcont := continuous_rationalExtend F L G
    (GaloisCohomology.Local.continuous_algebraMap F L)
  exact ⟨R.pullbackFixedPoints _ hcont emb he hsmul (fun σ => ρ σ) hρ hrange,
    R.pullbackFixedPoints_dist _ hcont emb he hsmul (fun σ => ρ σ) hρ hrange⟩

end KPBuildingAssignment

end Langlands.Geometry.Building
