import Langlands.Representation.RealReductive.VoganFineMultiplicity
import Langlands.Representation.RealReductive.VoganCompactOccurrence
import Langlands.Representation.RealReductive.VoganCuspidalLift
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Fine compact labels in the inducing principal series -/

set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair
universe u v w z t i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair

/-- Evaluation functional on a compact picture with inducing character `δ`.
The compact translates of this functional separate the vectors of the model. -/
structure CharacterEvaluation (P : ParabolicPair R) (hp : P.IsMinimal)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (W : ModuleRep.{v,u,z} R.harishChandraPair) where
  ev : W.Space →ₗ[ℂ] ℂ
  covariant (m : P.zeroLeviSubgroup) (y : W.Space) :
    ev (W.groupAction (P.zeroLeviToCompact hp m) y) = (δ m : ℂ) • ev y
  separates (y : W.Space) : (∀ k, ev (W.groupAction k y) = 0) → y = 0

variable {P : ParabolicPair R} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {W : ModuleRep.{v,u,z} R.harishChandraPair}

set_option maxHeartbeats 600000 in
/-- Evaluation at the identity, transported to any Harish-Chandra model. -/
theorem exists_characterEvaluation (hp : P.IsMinimal) {hδ : Continuous δ}
    {π : HilbertRepresentation.{v,t} G}
    (hi : P.IsNormalizedInduction (HilbertRepresentation.ofCharacter δ hδ) ν π)
    (hW : R.IsHarishChandraModel π.toFrechet W) : Nonempty (P.CharacterEvaluation hp δ W) := by
  let σ := HilbertRepresentation.ofCharacter δ hδ
  obtain ⟨e,he⟩ := hi.exists_equivalence
  obtain ⟨f,hf,_⟩ := (hW.equivalent_hilbertPairModule (σ := π)).trans
    (hilbertPairModule_equivalent R (σ := P.normalizedInduction σ ν) (τ := π) e he).symm
  obtain ⟨represent,hEmbed,hK,_⟩ := normalizedInductionSmoothComparison A G R P σ ν
  let l := inducedEvaluationRaw (P := P) (σ := σ) (ν := ν) represent
  refine ⟨⟨l.comp f.toLinearMap,?_,?_⟩⟩
  · intro m y
    let m' : P.zeroLevi.maximalCompact := ⟨m,by
      rw [P.zeroLevi_maximalCompact]
      exact P.mem_maximalCompact_of_mem_zeroLeviSubgroup hp m.property⟩
    refine (congrArg l (hf (P.zeroLeviToCompact hp m) y)).trans ?_
    exact inducedEvaluationRaw_K (P := P) (σ := σ) (ν := ν) represent hK m' (f y)
  · intro y hy
    apply f.injective
    rw [map_zero]
    apply eq_zero_of_inducedEvaluationRaw_K_eq_zero (P := P) (σ := σ) (ν := ν) represent hK hEmbed
    intro k
    exact (congrArg l (hf k y)).symm.trans (hy k)

end ParabolicPair

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group}
  {W : ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}
  (h : γ.IsFineCompactLabel Q P δ ν μ)
local notation "ρ" => μ.module.groupAction
set_option quotPrecheck false in
local notation "E" => P.inducingCharacterSpace h.1.1.isMinimal δ μ

/-- A covariant functional vanishing at one nonzero inducing eigenvector
vanishes on the whole compact type. -/
theorem covariant_vanishes (x : E) (hx : x ≠ 0) (l : μ.module.Space →ₗ[ℂ] ℂ)
    (hl : ∀ (m : P.zeroLeviSubgroup) y,
      l (ρ (P.zeroLeviToCompact h.1.1.isMinimal m) y) = (δ m : ℂ) • l y)
    (hz : l x = 0) : ∀ y, l y = 0 := by
  let U := ⨅ k : P.compactWeylNormalizer, LinearMap.ker (l.comp (ρ k))
  have mem (y : μ.module.Space) : y ∈ U ↔ ∀ k : P.compactWeylNormalizer, l (ρ k y) = 0 := by
    simp only [U,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hmem : x.val ∈ U := by
    apply (mem _).mpr
    intro k
    by_cases hk : k ∈ P.characterStabilizer δ
    · obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp
        h.inducingCharacterSpace_finrank_one ⟨_,h.stabilizer_mapsTo hk x.property⟩
      have he : c • x.val = ρ k x.val := congrArg Subtype.val hc
      rw [← he,map_smul,hz,smul_zero]
    · by_contra hn
      apply hk
      rw [P.mem_characterStabilizer]
      ext m
      apply mul_right_cancel₀ hn
      have he := hl m (ρ k x.val)
      rw [P.action_normalizerCharacter h.1.1.isMinimal δ μ x.property k m,map_smul] at he
      exact he
  have hu : U = ⊤ := by
    refine (h.1.normalizer_irreducible U ?_).resolve_left ?_
    · intro j hj y hy
      apply (mem _).mpr
      intro k
      rw [← Module.End.mul_apply,← map_mul]
      exact (mem _).mp hy (k * ⟨j,hj⟩)
    · intro he
      rw [he] at hmem
      exact hx (Subtype.ext hmem)
  intro y
  have he := (mem y).mp (by rw [hu]; exact Submodule.mem_top) 1
  change l (ρ 1 y) = 0 at he
  rwa [map_one,Module.End.one_apply] at he

/-- Evaluation on one inducing eigenvector detects compact intertwiners. -/
theorem intertwiner_eq_zero (e : P.CharacterEvaluation h.1.1.isMinimal δ W)
    (x : E) (hx : x ≠ 0) (f : μ.intertwiners W) (hf : e.ev (f x) = 0) : f = 0 := by
  have hz : ∀ y, e.ev (f y) = 0 := by
    refine h.covariant_vanishes x hx (e.ev.comp f.toLinearMap) ?_ hf
    intro m y
    change e.ev (f (ρ _ y)) = _
    rw [f.isIntertwining]
    exact e.covariant m (f y)
  ext y
  apply e.separates
  intro k
  change e.ev (W.groupAction k (f y)) = 0
  rw [← f.isIntertwining]
  exact hz _

variable {ι : Type i} [Fintype ι]
  {Y : ι → ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}

include h in
/-- A fine compact label has multiplicity one in the inducing principal series. -/
theorem occursOnceIn_inducing (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Y) :
    μ.OccursOnceIn W := by
  obtain ⟨f,hf⟩ := (h.occursIn_inducing hi).1
  obtain ⟨_,hδ,_,π,_,_,_,_,_,hp,hW,_⟩ := hi
  obtain ⟨e⟩ := ParabolicPair.exists_characterEvaluation h.1.1.isMinimal (π := π) hp hW
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp h.inducingCharacterSpace_finrank_one
  have hn : e.ev (f x) ≠ 0 := fun hz => hf (h.intertwiner_eq_zero e x hx f hz)
  refine finrank_eq_one_iff'.mpr ⟨f,hf,fun g => ⟨e.ev (g x) / e.ev (f x),?_⟩⟩
  apply sub_eq_zero.mp
  apply h.intertwiner_eq_zero e x hx
  change e.ev ((e.ev (g x) / e.ev (f x)) • f x - g x) = 0
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

include h in
/-- Exactly one inducing summand carries a given fine compact label. -/
theorem unique_inducing_piece (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Y) :
    ∃ a, μ.OccursOnceIn (Y a) ∧ ∀ b, μ.OccursIn (Y b) ↔ a = b := by
  have ho := h.occursOnceIn_inducing hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hi
  exact hs.unique_piece ho

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
