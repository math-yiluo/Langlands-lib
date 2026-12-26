import Langlands.Endoscopy.Weighted.GeometricBinaryTransport
import Langlands.Endoscopy.Weighted.LocalFaceProjection
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell
import Langlands.GroupScheme.Rational.MaximalTorusConjugatorCaseCConjugator
import Langlands.GroupScheme.Rational.RootSubgroupPositive

/-! # Geometric binary subgroups in parabolic chart radicals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo Nonstandard
open GroupScheme.LocalSplitCell GroupScheme.SplitExistence Geometry.Building.SplitIntegralPinning GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

local notation "test" F "," K => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F K))

namespace GeometricLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "b" => algebraBaseMap F K
local notation "H" => Functor.obj (GroupScheme.baseChange b) G

theorem overField_unipotent {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {i : T.toGrp ⟶ H} {ν : cocharacterLattice T}
    (he : Dynamic.baseChangeCocharacter b χ = CommGroupScheme.groupHom ν ≫ i)
    {w : Ga K ⟶ H} {α : characterLattice T} (hw : VectorGroup.IsTorusEquivariant i w α)
    (hp : 0 < latticePairing T α ν) (t : K) :
    overField K G (fieldRootPoint w t) ∈ (Dynamic.unipotent χ).carrier (test F, K) := by
  apply (SubgroupFunctor.mem_baseChange_affine_iff G (Dynamic.unipotent χ)
    (AffineWeil.sectionsCoeffEquiv K H (fieldRootPoint w t))).mp
  rw [← Dynamic.unipotent_baseChange, he, KostantRootMaps.fieldRootPoint_coeff]
  apply RelativeRoot.subgroup_le_dynamicUnipotent i ν hp _
  apply MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant _ _ _ hw _
  exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
end GeometricLie

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    (C : LocalLevi π ρ S) (a : Fin (C.parabolics.n + 1))
local notation "K" => SeparableClosure F
local notation "base" => algebraBaseMap F K
local notation "pin" => C.Q.toSplitPinning

/-- The defining cocharacter of the chart on the geometric ambient torus. -/
def geometricChartVector : cocharacterLattice (pin).torus :=
  cocharacterLattice.baseChange base C.Q.torus (C.chartVector a ≫ C.torus.hom)

theorem geometricChartVector_comp :
    Dynamic.baseChangeCocharacter base (C.torusMap (C.chartVector a)) =
      CommGroupScheme.groupHom (C.geometricChartVector a) ≫ (pin).inclusion := by
  rw [C.torusMap_eq, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic]
  rfl

theorem geometricChartVector_pair (j : C.Q.rootIndex) :
    latticePairing (pin).torus ((pin).rootDatum.root j) (C.geometricChartVector a) =
      (C.direction (C.chartVector a)).z (D.datum.root (C.A.index j).val) := by
  have h := C.root_direction (C.chartVector a) j
  change C.Q.rootDatum.toLinearMap (C.Q.rootDatum.root j) _ = _ at h
  rw [C.Q.isRootDatum.1] at h
  exact h

theorem chart_conj_mem (m : Points K C.M) {x : Points K C.G}
    (hx : x ∈ (Dynamic.unipotent (C.torusMap (C.chartVector a))).carrier (test F, K)) :
    (m ≫ C.i.hom.hom) * x * (m ≫ C.i.hom.hom)⁻¹ ∈
      (Dynamic.unipotent (C.torusMap (C.chartVector a))).carrier (test F, K) := by
  apply Dynamic.conj_mem_unipotent _ _ hx
  apply Dynamic.centralizer_le_parabolic
  rw [← ((C.centralizer_iff _).mpr (C.chart_zeros a)).2]
  exact ⟨m, rfl⟩

attribute [local instance] Facet.affineBaseChange
variable {C} {j : C.Q.rootIndex}
    (N : KostantRootMaps.RootLift C.Q.toSplitPinning
      ((latticeFixer C.B).comap (overField (SeparableClosure F) C.G).toMonoidHom) j)
    (r : KostantRootMaps C.Q.toSplitPinning (fun _ => 1)) (m : Points (SeparableClosure F) C.M)

theorem binary_chart_upper
    (hp : 0 < (C.direction (C.chartVector a)).z (D.datum.root (C.A.index j).val)) (t : K) :
    (m ≫ C.i.hom.hom) * overField K C.G (N.binary r (sl2Upper t)) * (m ≫ C.i.hom.hom)⁻¹ ∈
      (Dynamic.unipotent (C.torusMap (C.chartVector a))).carrier (test F, K) := by
  rw [N.binary_upper]
  apply C.chart_conj_mem a m
  exact overField_unipotent (C.geometricChartVector_comp a) (N.upper_weight r)
    ((C.geometricChartVector_pair a j).symm ▸ hp) t

theorem binary_chart_lower
    (hn : (C.direction (C.chartVector a)).z (D.datum.root (C.A.index j).val) < 0) (t : K) :
    (m ≫ C.i.hom.hom) * overField K C.G (N.binary r (sl2Lower t)) * (m ≫ C.i.hom.hom)⁻¹ ∈
      (Dynamic.unipotent (C.torusMap (C.chartVector a))).carrier (test F, K) := by
  rw [N.binary_lower]
  apply C.chart_conj_mem a m
  apply overField_unipotent (C.geometricChartVector_comp a) (N.lower_weight r) _ t
  rw [map_neg, LinearMap.neg_apply, C.geometricChartVector_pair]
  exact neg_pos.mpr hn

end LocalLevi
end Langlands.Endoscopy.Weighted
