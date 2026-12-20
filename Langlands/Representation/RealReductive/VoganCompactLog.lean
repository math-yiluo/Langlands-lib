import Langlands.Representation.RealReductive.VoganBottomStability
import Langlands.Representation.RealReductive.VoganCompactModel
import Langlands.Representation.RealReductive.CompactCartanRegularCentralizer

/-! # Compact Levi logarithms in the ambient identity component -/

noncomputable section
set_option autoImplicit false
universe u v
namespace Langlands.LinearLieGroup

/-- In a compact connected matrix group an element fixing a real Lie algebra vector
has a logarithm commuting with the vector. -/
theorem exists_fixed_log {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] {K H : Subgroup Aˣ} {B : LinearMap.BilinForm ℝ A}
    (hb : IsInvariantPositiveForm K B) (hle : H ≤ K) (hc : IsCompact (H : Set Aˣ))
    (hconn : IsConnected (H : Set Aˣ)) {X : A} (hx : X ∈ lieSubmodule H hc.isClosed)
    {g : Aˣ} (hg : g ∈ H) (hfix : Commute (g : A) X) :
    ∃ Y ∈ lieSubmodule H hc.isClosed, Commute X Y ∧ expUnit A Y = g := by
  let Z := H ⊓ Subgroup.centralizer {g}
  let J := identityComponent Z
  have hj : J ≤ H := (identityComponent_le Z).trans inf_le_left
  have hjc : IsCompact (J : Set Aˣ) := hc.of_isClosed_subset
    (isClosed_identityComponent (isClosed_inf_centralizer hc.isClosed g)) hj
  let L := lieSubmodule J hjc.isClosed
  have hm {Y : A} (hy : Y ∈ lieSubmodule H hc.isClosed) (he : Commute (g : A) Y) : Y ∈ L := by
    apply expUnit_smul_mem_identityComponent
    intro t
    refine Subgroup.mem_inf.mpr ⟨hy t,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    ext
    simp only [Units.val_mul,coe_expUnit]
    exact (he.smul_right t).exp_right.symm.eq
  have hg' : g ∈ J := by
    obtain ⟨Y,hy,he⟩ := subset_expUnit_image_of_isCompact hb hle hc hconn hg
    have h := hm hy (by rw [← he,coe_expUnit]; exact (Commute.refl Y).exp_left) 1
    rwa [one_smul,he] at h
  let U := L ⊓ (commutatorMap X).ker
  obtain ⟨T,ht⟩ := exists_isMaximalCommutative U
  have hxt : X ∈ T := ht.maximal X ⟨hm hx hfix,LinearMap.mem_ker.mpr
    (commutatorMap_eq_zero_iff.mpr (Commute.refl X))⟩ fun Y hy =>
      commutatorMap_eq_zero_iff.mp (LinearMap.mem_ker.mp (ht.le hy).2)
  have ht' : IsMaximalCommutative L T := by
    refine ⟨ht.le.trans inf_le_left,ht.commute,fun Y hy h => ht.maximal Y ⟨hy,?_⟩ h⟩
    exact LinearMap.mem_ker.mpr (commutatorMap_eq_zero_iff.mpr (h X hxt).symm)
  have hgt (Y) (hy : Y ∈ T) : Commute (g : A) Y := by
    apply commute_of_forall_commute_exp
    intro t
    have e := Subgroup.mem_centralizer_singleton_iff.mp
      (Subgroup.mem_inf.mp (identityComponent_le Z (ht'.le hy t))).2
    exact congrArg Units.val e.symm
  obtain ⟨Y,hy,he⟩ := exists_mem_expUnit_eq_of_commute hb (hj.trans hle) hjc
    (isConnected_identityComponent Z) ht' hg' hgt
  exact ⟨Y,fun t => hj (ht'.le hy t),ht.commute X hxt Y hy,he⟩

end Langlands.LinearLieGroup

namespace Langlands.RealReductive
open Langlands.LinearLieGroup RealReductiveGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
local notation "C" => R.compactModel
local notation "K" => R.maximalCompact
local notation "K₀" => Subgroup.connectedComponentOfOne R.maximalCompact
local notation "L" => Q.levi.group

theorem RealReductiveGroup.exists_compact_fixed_log {k : K} (hk : k ∈ K₀) {X : A}
    (hx : X ∈ R.compactLieAlgebra) (hc : Commute (R.toUnits (k : G) : A) X) :
    ∃ Y ∈ R.compactLieAlgebra, Commute X Y ∧ expUnit A Y = R.toUnits (k : G) := by
  have : CompactSpace (K) := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hcompact : IsCompact ((C).toUnits.range : Set Aˣ) := by
    have : CompactSpace (K₀) := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    rw [MonoidHom.coe_range]
    exact isCompact_range (C).isClosedEmbedding.continuous
  have hconn : IsConnected ((C).toUnits.range : Set Aˣ) := by
    have : ConnectedSpace (K₀) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    rw [MonoidHom.coe_range]
    exact isConnected_range (C).isClosedEmbedding.continuous
  rw [← R.compactModel_lieAlgebra] at hx ⊢
  exact exists_fixed_log R.isInvariantPositiveForm_compactToUnits_range
    (show (C).toUnits.range ≤ R.compactToUnits.range from by rintro _ ⟨s,rfl⟩; exact ⟨s.val,rfl⟩)
    hcompact hconn hx ⟨⟨k,hk⟩,rfl⟩ hc

namespace VoganThetaParabolic
/-- Compact Levi elements whose images lie in the identity component of the ambient compact group. -/
def compactIntersection (Q : VoganThetaParabolic R) : Subgroup Q.levi.group.maximalCompact :=
  (K₀).comap Q.levi.compactInclusion

theorem HasRootGeometry.normalizer (h : Q.HasRootGeometry γ.cartan γ.weight) :
    R.complexLieNormalizer Q.lie = R.compactGeneratorCentralizer γ.gradingGenerator := by
  rw [h.lie_eq_nonnegative]
  exact R.compactGrading_normalizer_eq γ.gradingGenerator
    (connectedRealPointsInnerType A G R γ.connectedRealPoints) γ.grading_span

set_option maxHeartbeats 800000 in
theorem HasRootGeometry.exists_parameter (h : Q.HasRootGeometry γ.cartan γ.weight)
    {k : (L).maximalCompact} (hk : k ∈ Q.compactIntersection) :
    ∃ X : (L).realKAlgebra, k = (L).maximalCompactOneParameter X.property 1 := by
  let Z := γ.gradingGenerator
  have hx : Z.val.val ∈ R.compactLieAlgebra := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨Z.val,Z.property,rfl⟩
  have hc : Commute (R.toUnits (Q.levi.compactInclusion k : G) : A) Z.val.val := by
    exact (R.mem_compactGeneratorCentralizer _ _).mp (h.normalizer.le k.val.property)
  obtain ⟨Y,hy,hxy,he⟩ := RealReductiveGroup.exists_compact_fixed_log
    (R := R) (k := Q.levi.compactInclusion k) hk hx hc
  have hym : Y ∈ (L).lieAlgebra := by
    apply (L).mem_lieAlgebra.mpr
    intro t
    obtain ⟨g,hg⟩ := R.mem_lieAlgebra.mp (R.compactLieAlgebra_le_lieAlgebra hy) t
    have hm : g ∈ R.complexLieNormalizer Q.lie := by
      rw [h.normalizer,R.mem_compactGeneratorCentralizer,hg]
      exact (hxy.symm.smul_left t).exp_left
    refine ⟨⟨g,hm⟩,?_⟩
    rw [Q.levi.toUnits_eq]
    exact hg
  have hreal : (⟨Y,hym⟩ : (L).lieAlgebra) ∈ (L).realKAlgebra := by
    rw [(L).mem_realKAlgebra,Q.levi.dagger_eq]
    exact R.dagger_eq_neg_of_mem_compactLieAlgebra hy
  refine ⟨⟨_,hreal⟩,Subtype.ext ((L).toUnits_injective ?_)⟩
  change (L).toUnits k.val = (L).toUnits ((L).exp ((1 : ℝ) • (⟨Y,hym⟩ : (L).lieAlgebra)))
  rw [one_smul,RealReductiveGroup.toUnits_exp,Q.levi.toUnits_eq]
  exact he.symm

end VoganThetaParabolic
end Langlands.RealReductive
