import Langlands.Representation.CuspidalInduction.KPTransport
import Langlands.Representation.CuspidalInduction.ChartMinimum

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

/-- The two global families and the single-apartment identity. The
pointwise topology clauses are projections of HasMoyPrasadTopology. -/
structure Filtration (P : ParahoricBuildingData G) where
  Z : P.CentralizerFiltration
  J : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G)
  K : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G)
  law : ∀ a r, J (P.apartmentMap a) r = Z.moyPrasad a r
  move : ∀ g x r, MovesGroup g (J x r) (J (g • x) r)
  mem : ∀ x r g, g ∈ K x r ↔ ∃ t > r, g ∈ J x t
  left : ∀ x s, 0 < s → ∃ r < s, ∀ t, r < t → t ≤ s → J x t = J x s
  right : ∀ x r, ∃ t > r, ∀ s, r < s → s ≤ t → J x s = K x r
  compact : ∀ x r, IsCompact (K x r : Set (rationalPoints G))
  isOpen : ∀ x r, IsOpen (K x r : Set (rationalPoints G))
  basis : ∀ x, (𝓝 (1 : rationalPoints G)).HasBasis (fun _ : ℝ≥0 => True)
    (fun s => (K x s : Set (rationalPoints G)))

namespace Filtration
variable (B : Filtration P)

theorem chart (x : P.Apartment) (r : ℝ≥0) :
    B.K (P.apartmentMap x) r = B.Z.moyPrasadPlus x r := by
  ext g
  simp only [B.mem,B.law,RootData.strict_mem]

theorem conjugate (g : rationalPoints G) (x : P.ReducedBuilding) (r : ℝ≥0) :
    MovesGroup g (B.K x r) (B.K (g • x) r) := by
  intro a
  simp only [B.mem]
  exact exists_congr fun t => and_congr_right fun _ => B.move g x t a

theorem anti (p : P.ReducedBuilding) : Antitone (B.J p) := by
  obtain ⟨g,x,rfl⟩ := P.exists_smul_apartmentMap p
  intro s t ht
  rw [← (B.move g _ s).eq_map,← (B.move g _ t).eq_map,B.law,B.law]
  exact Subgroup.map_mono (B.Z.moyPrasad_antitone x ht)

theorem lift_le (g : rationalPoints G) {x y : P.Apartment} {s t : ℝ≥0}
    (sub : B.Z.moyPrasadPlus x s ≤ B.Z.moyPrasadPlus y t) :
    B.K (g • P.apartmentMap x) s ≤ B.K (g • P.apartmentMap y) t := by
  rw [← (B.conjugate g _ s).eq_map,← (B.conjugate g _ t).eq_map,B.chart,B.chart]
  exact Subgroup.map_mono sub

theorem lift_fixes (tr : Connected.Transport P) (g : rationalPoints G)
    {x y : P.Apartment} (r : ℝ≥0) (le : P.parahoricAt y ≤ P.parahoricAt x) :
    B.K (g • P.apartmentMap y) r ≤
      MulAction.stabilizer (rationalPoints G) (g • P.apartmentMap x) := by
  rw [← (B.conjugate g _ _).eq_map,B.chart]
  rintro _ ⟨u,hu,rfl⟩
  have l := le (RootData.strict_sub B.Z y r hu)
  rw [← tr.standard] at l
  have e := ((Connected.belongs P).mp l).2
  apply MulAction.mem_stabilizer_iff.mpr
  rw [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,e]

theorem fixes (tr : Connected.Transport P) (p : P.ReducedBuilding) (r : ℝ≥0) :
    B.K p r ≤ MulAction.stabilizer (rationalPoints G) p := by
  obtain ⟨g,x,rfl⟩ := P.exists_smul_apartmentMap p
  exact B.lift_fixes tr g r le_rfl

end Filtration

end CuspidalInduction.RootMotion.KP
