import Langlands.Representation.RealReductive.VoganCuspidalPresentation
import Langlands.Representation.RealReductive.VoganStagedInduction

/-! # Transport of cuspidal data to the full parabolic in induction in stages -/

noncomputable section
open scoped InnerProductSpace
namespace Langlands.RealReductive
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair MeasureTheory
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {γ : VoganCharacterData R}

namespace VoganCharacterData

/-- The conditions on the coefficient alone, expressed in a specified subgroup
realization and including compact admissibility. -/
def HasCompactCoefficient (γ : VoganCharacterData R) {S : Subgroup G}
    (M : RealReductiveSubgroup R S) (σ : HilbertRepresentation.{v,w} S) : Prop :=
  IsAdmissibleLC σ.action M.group.maximalCompact ∧ σ.IsIrreducible ∧ σ.IsUnitary ∧
  (letI : MeasurableSpace S := borel _
   ∃ μ : Measure S, μ.IsHaarMeasure ∧ ∀ x y, MemLp (fun m => ⟪σ.action m x,y⟫_ℂ) 2 μ) ∧
  ∃ X : ModuleRep.{v,u,max u v w} M.group.harishChandraPair,
    M.group.IsHarishChandraModel σ.toFrechet X ∧ γ.IsCompactFactorStandardModule M X

theorem HasCompactCoefficient.transport {S S' : Subgroup G} (hs : S' = S)
    {M : RealReductiveSubgroup R S} (M' : RealReductiveSubgroup R S')
    {σ : HilbertRepresentation.{v,w} S} {τ : HilbertRepresentation.{v,w} S'}
    (h : γ.HasCompactCoefficient M σ) (e : σ.Space ≃ₗᵢ[ℂ] τ.Space)
    (he : ∀ (m : S) (m' : S'), (m' : G) = (m : G) →
      ∀ x, e (σ.action m x) = τ.action m' (e x)) : γ.HasCompactCoefficient M' τ := by
  subst S'
  have he' (m : S) := he m m rfl
  obtain ⟨ha,hi,hu,hμ,X,hx,hX⟩ := h
  refine ⟨?_,HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv e he' hi,?_,?_,?_⟩
  · have hk : M'.group.maximalCompact = M.group.maximalCompact := by
      ext m
      rw [M'.mem_maximalCompact, M.mem_maximalCompact]
    rw [hk]
    refine isAdmissible_of_linearIsometry (π := τ.action) (π' := σ.action)
      e.symm.toLinearIsometry ?_ ha
    intro m x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e.symm (τ.action m (e y)) = σ.action m (e.symm (e y))
    rw [← he',e.symm_apply_apply,e.symm_apply_apply]
  · intro m x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [← he',← he',e.inner_map_map,e.inner_map_map,hu]
  · let : MeasurableSpace S := borel _
    obtain ⟨μ,hμ,hL⟩ := hμ
    refine ⟨μ,hμ,fun x y => ?_⟩
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    simpa only [← he',e.inner_map_map] using hL a b
  · obtain ⟨Y,hy,hY⟩ := hX.change_realization M' hx
    have h₁ := (hy.equivalent_hilbertPairModule (σ := σ)).trans
      (hilbertPairModule_equivalent M'.group (σ := σ) (τ := τ) e he')
    obtain ⟨ρ,d,hd,h₂⟩ := isHarishChandraModel_hilbertPairModule M'.group τ
    exact ⟨Y,⟨ρ,d,hd,h₁.trans h₂⟩,hY⟩

end VoganCharacterData

namespace CuspidalInductionStages
variable {P : ParabolicPair R} {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} (d : CuspidalInductionStages P δ ν)

theorem full_hasSplitExponent (h : γ.HasSplitExponent P.splitPart ν) :
    γ.HasSplitExponent d.fullParabolic.splitPart d.fullExponent := by
  obtain ⟨ha,hν⟩ := h
  let hb := d.fullSplitPart.trans ha
  refine ⟨hb,fun X => ?_⟩
  erw [d.fullExponentRestriction ⟨(X : R.lieAlgebra),hb ▸ Submodule.mem_map_of_mem X.2⟩
    ⟨(X : R.lieAlgebra),ha ▸ Submodule.mem_map_of_mem X.2⟩ rfl]
  exact hν X

theorem full_compactCoefficient (h : γ.HasCuspidalData P δ ν)
    (ha : IsAdmissibleLC δ.action P.zeroLevi.maximalCompact) :
    γ.HasCompactCoefficient d.fullParabolic.zeroLeviRealization d.onFull := by
  obtain ⟨e,he⟩ := d.sameActionOnFull
  have hc : γ.HasCompactCoefficient P.zeroLeviRealization δ :=
    ⟨ha,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.exists_canonical_model⟩
  exact hc.transport d.fullZeroLevi d.fullParabolic.zeroLeviRealization e he

theorem full_hasCuspidalData (h : γ.HasCuspidalData P δ ν)
    (ha : IsAdmissibleLC δ.action P.zeroLevi.maximalCompact) :
    γ.HasCuspidalData d.fullParabolic d.onFull d.fullExponent := by
  have he : d.fullParabolic.splitSubgroup = P.splitSubgroup := by
    ext g
    simp only [ParabolicPair.mem_splitSubgroup,d.fullSplitPart]
  have hl : d.fullParabolic.leviSubgroup = P.leviSubgroup := by
    ext g
    simp only [ParabolicPair.mem_leviSubgroup,d.fullSplitPart]
  obtain ⟨_,hi,hu,hμ,X,hx,hX⟩ := d.full_compactCoefficient h ha
  exact ⟨d.full_hasSplitExponent h.1,he.trans h.2.1,hl.trans h.2.2.1,hi,hu,hμ,
    d.fullParabolic.zeroLeviRealization,X,d.fullParabolic.isZeroLeviRealization_zeroLeviRealization,
    hx,hX⟩

theorem full_presentation (h : γ.HasCuspidalData P δ ν) (hc : IsVoganCuspidalRepresentation P δ) :
    ∃ D : VoganCharacterData.CuspidalPresentation.{u,v,w} γ d.fullParabolic,
      IsDerivedRightAdjointValue (d.fullParabolic.cuspidalMap D.borel) D.borel.degree
        (d.fullParabolic.cuspidalInput d.fullExponent D.borel D.line)
        (hilbertPairModule R (d.fullParabolic.normalizedInduction d.onFull d.fullExponent)) :=
  (d.full_hasCuspidalData h hc.2.2.1).exists_presentation (d.full_compactCoefficient h hc.2.2.1).1

end CuspidalInductionStages
end Langlands.RealReductive
