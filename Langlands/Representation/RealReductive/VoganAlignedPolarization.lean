import Langlands.Representation.RealReductive.VoganCuspidalPolarization
import Langlands.Representation.RealReductive.VoganBottomExistence

/-! # From the compact-first polarization to aligned standard induction -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
open VoganCharacterData.HasThetaStableData
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "Q" => γ.thetaParabolic
local notation "B" => γ.alignedPair P hp
local notation "T" => γ.compactFirst P hp
local notation "t" => γ.compactFirst_chamber P hp
local notation "U" => γ.chamberCut (t)

section
variable {δ : (γ.alignedPair P hp).zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  (h : γ.HasThetaStableData γ.thetaParabolic (γ.alignedPair P hp) δ ν) (d : γ.HasPolarizationDifferential (γ.compactFirst P hp))
local notation "E" => h.cartanSource.lieEquiv (U) (γ.aligned_mixedMap_range P hp h)
local notation "a" => h.cartanSource.toCut (U) (γ.aligned_mixedMap_range P hp h)

/-- The compact-first line pulled back to the mixed Harish-Chandra pair. -/
abbrev alignedRestriction :=
  (γ.polarizationLine.{u,v,max u v w} (t) d).restrictAlong (a)
    (h.cartanSource.toCut_geometric (U) (γ.aligned_mixedMap_range P hp h))

/-- Coordinates on the compact-first line, with values in the mixed principal line. -/
def alignedLineEquiv : (γ.alignedRestriction.{u,v,w} P hp h d).Space ≃ₗ[ℂ] (principalLine.{u,v,w} h).Space :=
  ULift.moduleEquiv.trans (principalLineEquiv.{u,v,w} h).symm

set_option maxHeartbeats 1200000 in
theorem alignedLine_intertwines :
    (γ.alignedRestriction.{u,v,w} P hp h d).Intertwines (principalLine.{u,v,w} h)
      (γ.alignedLineEquiv.{u,v,w} P hp h d).toLinearMap := by
  let f := (γ.alignedLineEquiv.{u,v,w} P hp h d).toLinearMap
  have hlie (X : (Q).mixedLie (B)) (x : (γ.alignedRestriction.{u,v,w} P hp h d).Space) :
      f ((γ.alignedRestriction.{u,v,w} P hp h d).lieAction X x) =
        γ.polarizationWeight (T) (γ.cartanPart (t) ((E) X)) • f x := by
    rw [← map_smul]; rfl
  have hn (X : (Q).mixedLie (B)) (hx : ((Q).mixedMap (B)).lieHom X ∈ (Q).mixedRadical (B))
      (x : (γ.alignedRestriction.{u,v,w} P hp h d).Space) :
      f ((γ.alignedRestriction.{u,v,w} P hp h d).lieAction X x) = 0 := by
    rw [γ.mixedRadical_eq P hp] at hx
    rw [hlie,γ.cartanPart_zero (t) ((E) X) hx,map_zero,zero_smul]
  refine intertwines_principalLine.{u,v,w,max u v w} h (γ.alignedRestriction.{u,v,w} P hp h d) f ?_ ?_ ?_ ?_
  · intro k x
    rw [γ.compactFirst_character P hp h,← map_smul]; rfl
  · intro H x
    have he : γ.cartanPart (t) ((E) ((Q).mixedSectionLie (B) ((B).realParabolicSplitVector H))) =
        γ.splitCartanVector P hp H := by
      apply γ.cartanPart_eq
      change (γ.splitCartanVector P hp H).val - (γ.splitCartanVector P hp H).val ∈ (C).rootSum (T)
      rw [sub_self]; exact Submodule.zero_mem _
    rw [hlie,he,γ.compactFirst_weight_split P hp h.2.2.2.2.2.2.1 H]
    rfl
  · intro Y hY x
    refine hn _ ?_ x
    exact Submodule.mem_sup_right ⟨_,(B).one_tmul_mem_complexNilradical (Y := Y) hY,rfl⟩
  · intro N x
    refine hn _ ?_ x
    exact Submodule.mem_sup_left ⟨N.val,N.property,rfl⟩

set_option maxHeartbeats 900000 in
theorem alignedLine_equivalent : (principalLine.{u,v,w} h).IsEquivalentAlong (γ.polarizationLine.{u,v,max u v w} (t) d)
    h.cartanSource.compact.equiv.toMonoidHom (E) := by
  let e := γ.alignedLineEquiv.{u,v,w} P hp h d
  have he : (γ.alignedRestriction.{u,v,w} P hp h d).Intertwines (principalLine.{u,v,w} h) e.toLinearMap :=
    γ.alignedLine_intertwines P hp h d
  refine ⟨e.symm,?_,?_⟩
  · intro k x
    change e.symm ((principalLine.{u,v,w} h).groupAction k x) =
      (γ.alignedRestriction.{u,v,w} P hp h d).groupAction k (e.symm x)
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg ((principalLine.{u,v,w} h).groupAction k) (e.apply_symm_apply x).symm).trans
      (he.1 k (e.symm x)).symm
  · intro X x
    change e.symm ((principalLine.{u,v,w} h).lieAction X x) =
      (γ.alignedRestriction.{u,v,w} P hp h d).lieAction X (e.symm x)
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg ((principalLine.{u,v,w} h).lieAction X) (e.apply_symm_apply x).symm).trans
      (he.2 X (e.symm x)).symm

theorem compactFirst_value {M : ModuleRep.{v,u,z} R.harishChandraPair}
    (hm : γ.IsPolarizationValue.{u,v,w,z} (T) M) :
    IsDerivedRightAdjointValue ((Q).mixedMap (B)) (Q).degree (principalLine.{u,v,w} h) M := by
  obtain ⟨_,d',hm'⟩ := hm
  rw [γ.compactFirst_degree P hp]
  exact (h.cartanSource.derived_iff (U) (γ.aligned_mixedMap_range P hp h)
    (γ.alignedLine_equivalent.{u,v,w} P hp h d')).mpr hm'
end

theorem change_polarization {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)
    (D : CuspidalPresentation.{u,v,max v w} γ P) {M : ModuleRep.{v,u,z} R.harishChandraPair}
    (hm : IsDerivedRightAdjointValue (P.cuspidalMap D.borel) D.borel.degree
      (P.cuspidalInput ν D.borel D.line) M) :
    IsDerivedRightAdjointValue ((Q).mixedMap (B)) (Q).degree
      (principalLine.{u,v,w} (γ.alignedPair_data P hp ν hv hn)) M := by
  apply γ.compactFirst_value P hp (γ.alignedPair_data P hp ν hv hn)
  exact γ.derived_gallery P hp hv hn (D.splitFirst_value hp hv hm)
end VoganCharacterData

/-- For the comparison of cuspidal summands it suffices to prove
indecomposability for the pieces of the covered family. -/
theorem cuspidalComparison_of_indecomposable
    (hi : ∀ (γ : VoganCharacterData R) (P : ParabolicPair R) (ν : P.ComplexDual)
      (hv : γ.HasSplitExponent P.splitPart ν)
      (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0),
      ∀ i, ((coveredFamily.{u,v,w} (γ.alignedPair_data P hv.choose ν hv hn)).pieces i).IsIndecomposable) :
    VoganCuspidalComparisonStatement.{u,v,w} R := by
  intro _ P δ ν hc d S γ h
  obtain ⟨D,hd⟩ := d.full_presentation h hc
  have hv := d.full_hasSplitExponent h.1
  let ht := γ.alignedPair_data d.fullParabolic hv.choose d.fullExponent hv d.full_nonpositive
  let F := coveredFamily.{u,v,w} ht
  have hm := γ.change_polarization.{u,v,w,max v w} d.fullParabolic hv.choose hv d.full_nonpositive D hd
  exact S.refined_of_equivalent ht.coveredFamily_decomposition
    (hi γ d.fullParabolic d.fullExponent hv d.full_nonpositive) (hm.equivalent F.derived)
end Langlands.RealReductive
