import Langlands.Representation.RealReductive.VoganSummandComparison
import Langlands.Representation.RealReductive.VoganCuspidalComparisonStatement

/-! # Transport of refined standard decompositions to cuspidal summands -/

noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z r i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {X : ModuleRep.{v,u,w} R.harishChandraPair} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {F : ι → ModuleRep.{v,u,r} R.harishChandraPair} {γ : VoganCharacterData R}

/-- Equivalence of multiplicity spaces after a change of pair module. -/
def VoganCompactType.intertwinerCongr (μ : VoganCompactType.{u,v,r} R) (he : X.IsEquivalent Y) :
    μ.intertwiners X ≃ₗ[ℂ] μ.intertwiners Y :=
  let e := he.choose
  let f := e.toLinearMap.intertwiningMap_of_isIntertwiningMap X.groupAction Y.groupAction
    he.choose_spec.1
  let g := e.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap Y.groupAction X.groupAction
    he.choose_spec.inv.1
  { Representation.IntertwiningMap.llcomp _ _ _ f with
    invFun := fun t => g.comp t
    left_inv := fun t => Representation.IntertwiningMap.ext (LinearMap.ext fun x => e.symm_apply_apply (t x))
    right_inv := fun t => Representation.IntertwiningMap.ext (LinearMap.ext fun x => e.apply_symm_apply (t x)) }

theorem VoganCompactType.OccursOnceIn.of_moduleEquiv {μ : VoganCompactType.{u,v,r} R}
    (hμ : μ.OccursOnceIn X) (he : X.IsEquivalent Y) : μ.OccursOnceIn Y :=
  (μ.intertwinerCongr he).finrank_eq.symm.trans hμ

theorem IsPairModuleDirectSum.reindex (h : IsPairModuleDirectSum X F) (e : κ ≃ ι) :
    IsPairModuleDirectSum X (fun a => F (e a)) := by
  obtain ⟨l,hl,hb⟩ := h
  refine ⟨fun a => l (e a),fun a => hl (e a),?_⟩
  have hfun (x : ∀ a, (F (e a)).Space) : ∑ a, l (e a) (x a) =
      ∑ b, l b (Equiv.piCongrLeft (fun i => (F i).Space) e x b) := by
    rw [← Equiv.sum_comp e]
    simp only [Equiv.piCongrLeft_apply_apply]
  simp_rw [hfun]
  exact hb.comp (Equiv.piCongrLeft _ e).bijective

omit [IsTopologicalGroup G] in
theorem HilbertRepresentation.IsOrthogonalSumOf.reindex
    {π : HilbertRepresentation.{v,w} G} {ρ : ι → HilbertRepresentation.{v,z} G}
    (h : π.IsOrthogonalSumOf ρ) (e : κ ≃ ι) : π.IsOrthogonalSumOf (fun a => ρ (e a)) := by
  obtain ⟨l,hl,ho,hs⟩ := h
  refine ⟨fun a => l (e a),fun a => hl (e a),fun a b hab => ho _ _ (e.injective.ne hab),?_⟩
  intro x
  obtain ⟨y,hy⟩ := hs x
  exact ⟨fun a => y (e a),(Equiv.sum_comp e (fun b => l b (y b))).trans hy⟩

theorem VoganCharacterData.IsInducingPrincipalSeriesDecomposition.reindex
    {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
    {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
    {Z : ι → ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
    (h : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Z) (e : κ ≃ ι) :
    γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W (fun b => Z (e b)) := by
  obtain ⟨hq,hδ,D,π,δ₁,π₁,U,V,hr,hπ,hw,hd,hu,ho,hπ₁,he,hv,hs⟩ := h
  exact ⟨hq,hδ,D,π,δ₁,π₁,fun b => U (e b),fun b => V (e b),hr,hπ,hw,hd,hu,ho.reindex e,
    hπ₁,he,fun b => hv (e b),hs.reindex e⟩

variable {M : ModuleRep.{v,u,max u v w} R.harishChandraPair}
  {N : ι → ModuleRep.{v,u,max u v w} R.harishChandraPair}
  {T : κ → ModuleRep.{v,u,w} R.harishChandraPair}

namespace VoganCharacterData.IsRefinedStandardDecomposition

theorem labels (h : γ.IsRefinedStandardDecomposition M N) :
    IsPairModuleDirectSum M N ∧ ∀ a, ∃ μ : VoganCompactType.{u,v,0} R,
      μ.OccursOnceIn M ∧ μ.OccursIn (N a) := by
  obtain ⟨Λ,l,s,_,Q,P,δ,ν,W,Z,D,f,o,t,_,_,_,hs,_,_,_,_,_,ht,_,hm,hy,_⟩ := h
  refine ⟨hs,fun a => ?_⟩
  obtain ⟨c,rfl⟩ := t.surjective a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep c
  exact ⟨l b,hm b,(hy b _).mpr (ht b)⟩

theorem transport (h : γ.IsRefinedStandardDecomposition M N) (e : κ ≃ ι)
    (he : X.IsEquivalent M) (hf : ∀ b, (T b).IsEquivalent (N (e b)))
    (hs : IsPairModuleDirectSum X T) : γ.IsRefinedStandardDecomposition X T := by
  obtain ⟨Λ,l,s,hΛ,Q,P,δ,ν,W,Z,D,f,o,t,hi,hx,hz,_,hl,hc,hf',hu,ho,ht,ha,hm,hy,hm'⟩ := h
  refine ⟨Λ,l,fun b => e.symm (s b),hΛ,Q,P,δ,ν,W,fun b => Z (e b),D,f,o,t.trans e.symm,
    hi.reindex e,hx.of_equivalent he.symm,fun b => (hz (e b)).of_equivalent (hf b).symm,hs,
    hl,hc,hf',hu,?_,fun b => congrArg e.symm (ht b),?_,fun b => (hm b).of_moduleEquiv he.symm,?_,?_⟩
  · intro a b
    rw [ho]
    exact (e.exists_congr_right).symm
  · intro b a
    exact (ha b _).trans e.symm_apply_eq.symm
  · intro b a
    rw [e.symm_apply_eq,← hy]
    exact ⟨fun h => h.of_moduleEquiv (hf a),fun h => h.of_moduleEquiv (hf a).symm⟩
  · intro b
    have heq := hf (e.symm (s b))
    rw [e.apply_symm_apply] at heq
    exact (hm' b).of_moduleEquiv heq.symm

end VoganCharacterData.IsRefinedStandardDecomposition

/-- Comparison with the full principal series suffices for every choice of
cuspidal summands if the refined standard summands are indecomposable. -/
theorem CuspidalInductionSummands.refined_of_equivalent
    {P : ParabolicPair R} {δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} {d : CuspidalInductionStages P δ ν} (S : CuspidalInductionSummands d)
    (h : γ.IsRefinedStandardDecomposition M N) (hi : ∀ a, (N a).IsIndecomposable)
    (he : (hilbertPairModule R
      (d.fullParabolic.normalizedInduction d.onFull d.fullExponent)).IsEquivalent M) :
    γ.IsRefinedStandardDecomposition
      (hilbertPairModule R (d.fullParabolic.normalizedInduction d.onFull d.fullExponent))
      (fun i => hilbertPairModule R (S.induce i)) := by
  have hR := connectedRealPointsInnerType A G R γ.connectedRealPoints
  obtain ⟨hs,hl⟩ := h.labels
  obtain ⟨e,hf⟩ := S.isPairModuleDirectSum.matching hs he (fun i => S.smallestSubmodule i hR) hi hl
  exact h.transport e he hf S.isPairModuleDirectSum

end Langlands.RealReductive
