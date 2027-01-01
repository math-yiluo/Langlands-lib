import Langlands.Representation.RealReductive.CayleyCentralIndex
import Langlands.Representation.RealReductive.CayleyNormOneReduction
import Langlands.Representation.RealReductive.EllipticCartanNormalizerComponents

/-! # The subgroup of components represented by the compact part of a Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 3400000

section Inclusion
variable (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
local notation "Q" => P.zeroLeviParabolic S hle
local notation "M" => P.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M

/-- Inclusion of the norm-one group of the finer zero Levi in the coarser zero Levi. -/
def nestedZeroGroupInclusion : S.zeroLevi.zeroGroup →* M :=
  (Q).zeroLeviSubgroup.subtype.comp
    ((P.zeroLeviParabolicCoefficientEquiv S hle).symm.toMulEquiv.toMonoidHom.comp
      S.zeroLevi.zeroGroup.subtype)

local notation "f" => P.nestedZeroGroupInclusion S hle

theorem coe_nestedZeroGroupInclusion (b : S.zeroLevi.zeroGroup) :
    ((f b : M) : G) = ((b : S.zeroLeviSubgroup) : G) := rfl

private theorem exists_normalizer_mul_component (hI : R.IsInnerType)
    {t : LieSubalgebra ℝ S.zeroLevi.lieAlgebra} (ht : S.zeroLevi.IsCompactCartan t) (g : M) :
    ∃ b ∈ Subgroup.normalizer (S.zeroLevi.cartanSubgroup t : Set S.zeroLevi.zeroGroup),
      ∃ x ∈ H, g = f b * x := by
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hK := S.zeroLevi_isInnerType (S.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  obtain ⟨m,x,hx⟩ := (Q).exists_compactLevi_mul_component hJ g
  let y := (Q).compactLeviToZeroLevi m
  let E := P.zeroLeviParabolicCoefficientEquiv S hle
  let z : S.zeroLevi.zeroGroup := ⟨E y,by rw [S.zeroLevi_zeroGroup_eq_top]; trivial⟩
  have hz : f z = (y : M) := congrArg Subtype.val (E.symm_apply_apply y)
  obtain ⟨b,hb⟩ := S.zeroLevi.surjective_cartanNormalizerComponentMap hK ht.isEllipticCartan
    (QuotientGroup.mk' _ z)
  have he : b.val⁻¹ * z ∈ Subgroup.connectedComponentOfOne S.zeroLevi.zeroGroup :=
    QuotientGroup.eq.mp hb
  have hc : Continuous (f) := continuous_subtype_val.comp (E.symm.continuous.comp continuous_subtype_val)
  have ha := hc.mapsTo_connectedComponent 1 he
  rw [map_one] at ha
  refine ⟨b.val,b.property,f (b.val⁻¹ * z) * x.val, (H).mul_mem ha x.property, ?_⟩
  rw [map_mul,map_inv,← mul_assoc,mul_inv_cancel_left,hz]
  exact hx
end Inclusion

namespace RelativeCorootFamily
variable {S : ParabolicPair R} (F : S.RelativeCorootFamily n) (P : ParabolicPair R)
  (hle : P.splitPart ≤ S.splitPart)
local notation "M" => P.zeroLeviSubgroup
local notation "W" => (Subgroup.connectedComponentOfOne M ⊔ Subgroup.center M : Subgroup M)
local notation "B" => S.zeroLevi.cartanSubgroup (S.zeroLeviCartan RealReductive.zeroLeviLieAlgebra F.h)
local notation "f" => P.nestedZeroGroupInclusion S hle

/-- Adjoin to the identity component and center in the coarser zero Levi
all elements of the compact part of the original Cartan. -/
def cartanComponents : Subgroup M := W ⊔ (B).map (f)

theorem cartanComponents_normal (hI : R.IsInnerType) : (F.cartanComponents P hle).Normal := by
  have ht := S.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra F.hh F.hS
  apply Subgroup.normalizer_eq_top_iff.mp
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨b,hb,x,hx,rfl⟩ := P.exists_normalizer_mul_component S hle hI ht g
  apply Subgroup.mul_mem
  · apply Subgroup.inf_normalizer_le_normalizer_sup (W) ((B).map (f))
    refine ⟨?_,Subgroup.le_normalizer_map (f) ⟨b,hb,rfl⟩⟩
    rw [Subgroup.normalizer_eq_top]
    trivial
  · exact Subgroup.le_normalizer (Subgroup.mem_sup_left (Subgroup.mem_sup_left hx))

theorem cartanCompactPart_mem_cartanComponents (b : R.cartanCompactPart F.h) :
    ((b : R.zeroGroup) : G) ∈ (F.cartanComponents P hle).map (M).subtype := by
  obtain ⟨e,he⟩ := S.exists_zeroLeviCartanGroup_equiv RealReductive.zeroLeviLieAlgebra F.hh F.hS
  obtain ⟨x,rfl⟩ := e.surjective b
  exact ⟨f x.val, Subgroup.mem_sup_right ⟨x.val,x.property,rfl⟩,he x⟩

/-- Count using only the components represented by the original compact
Cartan part, modulo the center of the coarser zero Levi. -/
theorem hasCayleyDecomposition_of_cartanComponents
    {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1))
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity ρ)
    (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hf : ∀ i g, ¬ F.IsSingleFlip i g)
    (hb : P.leviSubgroup = ⊤ ∨ (Module.finrank ℂ (S.normalizedInduction ρ ν).commutant - 1) *
        centralComponentIndex (F.cartanComponents P hp.1) < 2 ^ (n+1)) :
    S.HasCayleyDecomposition ρ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hs : S.IsBasicData ρ ν := ⟨F.isCuspidal,.inl hd⟩
  obtain ⟨Y,hY,ho⟩ := S.exists_lexRegular (Submodule.inclusion hp.1 P.regularElement)
  let T := S.withRegular Y hY
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ (Submodule.inclusion hp.1 P.regularElement) := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  have hg : (P.zeroLeviParabolic T hp.1).HasGeneratingCorootFamily
      (P.zeroLeviParabolicCoefficient T hp.1 ρ) (n+1) := F.hasGeneratingCorootFamily ρ P hp hd hv hx hf
  have hd' := P.zeroLeviParabolicCoefficient_discreteSeries T hp.1 ρ hd
  obtain ⟨m,hm,_⟩ := (P.zeroLeviParabolic T hp.1).exists_fineInductionSum_of_generatingCorootFamily
    (P.zeroLeviParabolicCoefficient T hp.1 ρ) hJ hd' hg
  have hinner : (P.zeroLeviParabolic T hp.1).HasFineInductionSum (P.zeroLeviParabolicCoefficient T hp.1 ρ)
      (P.zeroLeviParabolicInnerParameter T hp.1 ν) m := by
    rw [show P.zeroLeviParabolicInnerParameter T hp.1 ν = 0 from hp.innerParameter_eq_zero F.C ν hn]
    exact hm
  refine (S.hasCayleyDecomposition_iff_exists_fineInductionSum ρ ν hR).mpr
    ⟨m,S.hasFineInductionSum_of_withRegular ρ ν Y hY hR hs hν
      (P.hasFineInductionSum_of_zeroLeviParabolic T hp.1 ρ ν hI hd.1 hs.isUnitary hν hclosed hinner ?_)⟩
  apply hb.imp_right
  intro h
  apply (S.finrank_commutant_withRegular ρ ν Y hY hR hs hν).le.trans
  let U := F.cartanComponents P hp.1
  let : U.Normal := F.cartanComponents_normal P hp.1 hI
  have hU : (P.zeroLeviParabolic T hp.1).HasComponentCartanBound U :=
    (T.hasComponentCartanBound_zeroLeviParabolic_iff P hp.1 U F.hh F.hS).mpr
      (F.cartanCompactPart_mem_cartanComponents P hp.1)
  have hc := P.isCuspidal_zeroLeviParabolic T hp.1 F.isCuspidal
  by_contra! hlt
  exact h.not_ge ((hg.le_mul_centralComponentIndex hJ hc hd' hm (U := U) le_sup_left hU).trans
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt)))

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
