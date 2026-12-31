import Langlands.Representation.RealReductive.VoganSharedBlocks
import Langlands.Representation.RealReductive.VoganAlignedPolarization

/-! # A count criterion for comparison of cuspidal summands -/
noncomputable section
set_option autoImplicit false
universe u v w z r i j
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {X : ModuleRep.{v,u,w} R.harishChandraPair} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {F : ι → ModuleRep.{v,u,w} R.harishChandraPair} {H : κ → ModuleRep.{v,u,z} R.harishChandraPair}

namespace IsPairModuleDirectSum

theorem sharedBlocks (B : ModuleRep.Biproduct X F) (C : ModuleRep.Biproduct Y H)
    {e : X.Space ≃ₗ[ℂ] Y.Space} (he : X.Intertwines Y e.toLinearMap)
    (hl : ∀ b, ∃ μ : VoganCompactType.{u,v,0} R, μ.OccursOnceIn Y ∧ μ.OccursIn (H b)) :
    Nonempty (B.SharedBlocks C e) := by
  classical
  have hf : IsPairModuleDirectSum X F := ⟨B.j,B.hj,B.bijective⟩
  suffices h : ∀ b, ∃ a, ∃ x : (F a).Space, x ≠ 0 ∧
      C.j b (C.p b (e (B.j a x))) = e (B.j a x) by
    choose s hs using h
    exact ⟨⟨s,hs⟩⟩
  intro b
  obtain ⟨μ,hm,m,hne⟩ := hl b
  obtain ⟨a,_,ha⟩ := hf.unique_piece (hm.of_moduleEquiv ⟨e.symm,he.inv⟩)
  obtain ⟨y,hy⟩ : ∃ y, m y ≠ 0 := by
    by_contra! hz
    exact hne (Representation.IntertwiningMap.ext (LinearMap.ext hz))
  let x := e.symm (C.j b (m y))
  have hzero (i : ι) (hia : i ≠ a) : B.p i x = 0 := by
    let f := (B.p i).comp (e.symm.toLinearMap.comp (C.j b))
    have ht : (H b).Intertwines (F i) f := (B.hp i).comp_map (he.inv.comp_map (C.hj b))
    let t := f.intertwiningMap_of_isIntertwiningMap (H b).groupAction (F i).groupAction ht.1
    have hz : t.comp m = 0 := by
      by_contra h
      exact hia ((ha i).mp ⟨_,h⟩).symm
    exact congrArg (fun g : μ.intertwiners (F i) => g y) hz
  have hproj : B.j a (B.p a x) = x := by
    have h := B.expand x
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [hzero i hi,map_zero]) (by simp)] at h
    exact h
  have h : e (B.j a (B.p a x)) = C.j b (m y) := (congrArg e hproj).trans (e.apply_symm_apply _)
  refine ⟨a,B.p a x,fun hz => hy ?_,by rw [h,C.projection_inclusion]⟩
  rw [hz,map_zero,map_zero] at h
  exact (C.projection_inclusion b (m y)).symm.trans ((congrArg (C.p b) h.symm).trans (map_zero _))

theorem count_comparison (hf : IsPairModuleDirectSum X F) (hh : IsPairModuleDirectSum Y H)
    (he : X.IsEquivalent Y) (hs : ∀ a, (F a).HasInvertibleStabilizers)
    (hl : ∀ b, ∃ μ : VoganCompactType.{u,v,0} R, μ.OccursOnceIn Y ∧ μ.OccursIn (H b)) :
    Fintype.card κ ≤ Fintype.card ι ∧
      (Fintype.card ι ≤ Fintype.card κ → ∃ e : ι ≃ κ, ∀ a, (F a).IsEquivalent (H (e a))) := by
  obtain ⟨B⟩ := ModuleRep.Biproduct.of_bijective hf.choose hf.choose_spec.1 hf.choose_spec.2
  obtain ⟨C⟩ := ModuleRep.Biproduct.of_bijective hh.choose hh.choose_spec.1 hh.choose_spec.2
  obtain ⟨e,he⟩ := he
  obtain ⟨S⟩ := sharedBlocks B C he hl
  refine ⟨Fintype.card_le_of_injective _ (S.injective he hs),fun hc => ?_⟩
  let t := Equiv.ofBijective S.index (S.bijective he hs hc)
  refine ⟨t.symm,fun a => ?_⟩
  have h : (H (t.symm a)).IsEquivalent (F (t (t.symm a))) := S.equivalent he hs hc _
  rw [t.apply_symm_apply] at h
  exact h.symm

end IsPairModuleDirectSum

open VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {P : ParabolicPair R}
  {δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {d : CuspidalInductionStages P δ ν}

/-- The number of standard pieces in the covered family for the aligned parabolic. -/
def CuspidalInductionStages.alignedCount (d : CuspidalInductionStages P δ ν)
    (h : γ.HasCuspidalData P δ ν) : ℕ :=
  let hv := d.full_hasSplitExponent h.1
  (coveredFamily.{u,v,w} (γ.alignedPair_data d.fullParabolic hv.choose
    d.fullExponent hv d.full_nonpositive)).n

theorem CuspidalInductionSummands.count_comparison (S : CuspidalInductionSummands d)
    (hc : IsVoganCuspidalRepresentation P δ) (h : γ.HasCuspidalData P δ ν) :
    d.alignedCount h ≤ S.count ∧ (S.count ≤ d.alignedCount h →
      γ.IsRefinedStandardDecomposition
        (hilbertPairModule R (d.fullParabolic.normalizedInduction d.onFull d.fullExponent))
        (fun i => hilbertPairModule R (S.induce i))) := by
  obtain ⟨D,hd⟩ := d.full_presentation h hc
  have hv := d.full_hasSplitExponent h.1
  let ht := γ.alignedPair_data d.fullParabolic hv.choose d.fullExponent hv d.full_nonpositive
  let T := coveredFamily.{u,v,w} ht
  have hm := γ.change_polarization.{u,v,w,max v w} d.fullParabolic hv.choose hv d.full_nonpositive D hd
  have he := hm.equivalent T.derived
  have hR := connectedRealPointsInnerType A G R γ.connectedRealPoints
  have hs (i : Fin S.count) : (hilbertPairModule R (S.induce i)).HasInvertibleStabilizers := by
    obtain ⟨ha,⟨V⟩⟩ := S.smallestSubmodule i hR
    exact V.invertibleStabilizers ha
  have hr : γ.IsRefinedStandardDecomposition T.total T.pieces := ht.coveredFamily_decomposition
  obtain ⟨hh,hl⟩ := hr.labels
  obtain ⟨hle,hmatch⟩ := S.isPairModuleDirectSum.count_comparison hh he hs hl
  rw [Fintype.card_fin,Fintype.card_fin] at hle hmatch
  refine ⟨hle,fun hcount => ?_⟩
  obtain ⟨e,hf⟩ := hmatch hcount
  exact hr.transport e he hf S.isPairModuleDirectSum

theorem cuspidalComparison_of_count
    (hle : ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), IsVoganCuspidalRepresentation P δ →
      ∀ (d : CuspidalInductionStages P δ ν) (S : CuspidalInductionSummands d)
      (γ : VoganCharacterData R) (h : γ.HasCuspidalData P δ ν), S.count ≤ d.alignedCount h) :
    VoganCuspidalComparisonStatement.{u,v,w} R := by
  intro _ P δ ν hc d S γ h
  exact (S.count_comparison hc h).2 (hle P δ ν hc d S γ h)

end Langlands.RealReductive
