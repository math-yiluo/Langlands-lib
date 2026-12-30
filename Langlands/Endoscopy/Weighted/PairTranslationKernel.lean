import Langlands.Endoscopy.Weighted.PairTorusTranslations
import Langlands.Endoscopy.Weighted.ScalarTorusFixed

/-! # The kernel of the translation action on torus cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
open Langlands.AlgebraicGeometry.PointTopology ClassFieldTheory.Local
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
private local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance source {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffine (baseChanged F E G).X.left :=
  isAffine_of_isAffineHom (baseChanged F E G).X.hom
private local instance finiteType {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] {E : Type u} [Field E] [Algebra F E] :
    LocallyOfFiniteType (baseChanged F E G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F E)))
open Plancherel _root_.Topology
attribute [local instance] actualDescentPointTop descentPointGroup

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem compact_comap_chart {E : Type u} [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (he : IsClosedEmbedding (algebraMap F E)) (M : IntegralModel ↥𝒪[E] E (baseChanged F E G))
    (d : rationalPoints (baseChanged F E G)) :
    IsCompact (M.integralPoints.comap (pointInChart d) : Set (rationalPoints G)) := by
  have he' : IsClosedEmbedding (rationalExtend F E G) := RegularSlice.closed_extend he
  have hd : IsClosedEmbedding (pointInChart d) :=
    (Homeomorph.mulRight d⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft d).isClosedEmbedding.comp he')
  exact hd.isCompact_preimage M.isCompact_integralPoints_localField

end RationalLie

namespace LocalLevi.ToralModel
variable (A : C.ToralModel)

/-- Rational points which are integral after an unramified change of coordinates. -/
def chartSubgroup (g : rationalPoints M₀) : Subgroup (rationalPoints C.M) :=
  A.levi.baseChangeUnramified.integralPoints.comap (pointInChart g)

theorem chartSubgroup_compact (g : rationalPoints M₀) :
    IsCompact (A.chartSubgroup g : Set (rationalPoints C.M)) := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨E, -⟩ := A.exists_splitting_stage
  obtain ⟨Q, -, d, hd⟩ := towerPoint_finite E g
  have eq : A.chartSubgroup g = (A.levi.baseChangeValued Q.K).integralPoints.comap
      (pointInChart d) := by
    ext y
    rw [chartSubgroup, Subgroup.mem_comap, Subgroup.mem_comap, ← towerPoint_mem_modelPoints_iff,
      ← pointInChart_tower hd, towerPoint_stage_integral_iff]
  rw [eq]
  exact RationalLie.compact_comap_chart (TorusFixedPoints.closed_embedding Q) _ d

end LocalLevi.ToralModel

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
    {c : LeviClasses (U.y b)} (R : U.StabilizerTorus b c)
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints

/-- The integral points in the chart pull back to exactly the common norm kernel. -/
theorem chart_unit_iff (x : rationalPoints R.T.toGrp) :
    pointInChart (P.change c) (rationalPoints.map R.j x) ∈ K₀ ↔
      x ∈ rationalCommonNormKernel R.T.toGrp := by
  refine ⟨fun hx => ?_, P.chart_unit R x⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsAffineHom R.T.X.hom := R.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine R.T.X.left := isAffine_of_isAffineHom R.T.X.hom
  have : IsClosedImmersion R.j.hom.hom.left := R.maximal.2.1
  have : Smooth R.T.toGrp.X.hom := R.maximal.1.smooth
  let : TopologicalSpace (rationalPoints R.T.toGrp) := rationalPointTopology F R.T.X
  have he : IsClosedEmbedding (rationalPoints.map R.j) := isClosedEmbedding_rationalPointMap F R.j.hom.hom
  exact compactSubgroup_le_rationalCommonNormKernel R.T.toGrp
    ((A.chartSubgroup (P.change c)).comap (rationalPoints.map R.j))
    (he.isCompact_preimage (A.chartSubgroup_compact _)) hx

theorem translation_integral_iff (l : R.Parameters) : P.translation R l ∈ K₀ ↔ l = 1 := by
  constructor
  · intro hl
    have := TorusOrders.finite R.T R.maximal.1
    have h := (P.chart_unit_iff R (TorusOrders.representative R.T R.maximal.1 l)).mp hl
    rw [← TorusOrders.orders_eq_zero, TorusOrders.representative,
      TranslationLattice.sectionHom_spec] at h
    exact congrArg Multiplicative.ofAdd (show l.toAdd = 0 from Subtype.ext h)
  · rintro rfl
    rw [map_one]
    exact (K₀).one_mem

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
