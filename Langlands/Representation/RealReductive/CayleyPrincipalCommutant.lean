import Langlands.Representation.RealReductive.CayleyFineCount
import Langlands.Representation.RealReductive.CayleyComponentCount

/-! # The commutant bound for the auxiliary imaginary principal series -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.RealReductive
open Module Langlands.Archimedean HarishChandraPair
universe u v w z i

namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] {ι : Type i} [Fintype ι]

/-- A finite orthogonal decomposition into pairwise inequivalent irreducibles. -/
def IsMultiplicityFreeSumOf (π : HilbertRepresentation.{v,w} G)
    (τ : ι → HilbertRepresentation.{v,z} G) : Prop :=
  π.IsOrthogonalSumOf τ ∧ ∀ a b, (τ a).IsEquivalent (τ b) → a = b

theorem IsMultiplicityFreeSumOf.finrank_commutant {π : HilbertRepresentation.{v,w} G}
    {τ : ι → HilbertRepresentation.{v,z} G} (hs : π.IsMultiplicityFreeSumOf τ) (hu : π.IsUnitary) :
    Module.finrank ℂ π.commutant = Fintype.card ι := by
  refine le_antisymm ?_ (hs.1.card_le_finrank_commutant hu)
  have hb := (hs.1.commutant_bound hu Finset.univ.diag (by
    intro a b he
    simp [hs.2 a b he])).2
  simpa using hb
end HilbertRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem HilbertRepresentation.IsOrthogonalSumOf.pairModuleSum
    (R : RealReductiveGroup A G) {ι : Type i} [Fintype ι] {π : HilbertRepresentation.{v,w} G}
    {τ : ι → HilbertRepresentation.{v,z} G} (hs : π.IsOrthogonalSumOf τ) :
    IsPairModuleDirectSum (hilbertPairModule R π) (fun a => hilbertPairModule R (τ a)) := by
  obtain ⟨e,he,ho,hsum⟩ := hs
  refine isPairModuleDirectSum_of_orthogonal R (π := π) (τ := τ) e (fun a => (he a).2) ho ?_
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := hsum v
  exact Submodule.sum_mem _ fun a _ =>
    (le_iSup (fun b => LinearMap.range (e b).toLinearMap) a) ⟨x a,rfl⟩

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)
local notation "L" => Q.levi.group
set_option quotPrecheck false in
local notation "W" => hilbertPairModule (L) h.imaginarySeries

/-- A fine type occurring at the imaginary projection is a label and occurs once. -/
theorem once_of_imaginarySeries {μ : VoganCompactType.{u,v,w} L}
    (hm : γ.IsFineCompactType Q P δ ν μ) (ho : μ.OccursIn (W)) :
    γ.IsFineCompactLabel Q P δ ν μ ∧ μ.OccursOnceIn (W) := by
  let σ := HilbertRepresentation.ofCharacter δ h.continuous_character
  obtain ⟨e⟩ := ParabolicPair.exists_characterEvaluation h.isMinimal (π := h.imaginarySeries)
    (P.isNormalizedInduction_normalizedInduction (P.imaginaryProjection ν) σ)
    (isHarishChandraModel_hilbertPairModule L h.imaginarySeries)
  obtain ⟨f,hf⟩ := ho
  obtain ⟨x,hx,he⟩ := e.exists_eigenvector h.continuous_character hf
  have hn : x ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at he
    exact zero_ne_one he
  have hl : γ.IsFineCompactLabel Q P δ ν μ :=
    ⟨hm,x,hn,fun m => ⟨P.mem_maximalCompact_of_mem_zeroLeviSubgroup h.isMinimal m.property,
      (P.mem_inducingCharacterSpace h.isMinimal δ μ).mp hx m⟩⟩
  refine ⟨hl,finrank_eq_one_iff'.mpr ⟨f,hf,fun g => ⟨e.ev (g x),?_⟩⟩⟩
  apply sub_eq_zero.mp
  apply hl.intertwiner_eq_zero e ⟨x,hx⟩ (fun hz => hn (congrArg Subtype.val hz))
  change e.ev (e.ev (g x) • f x - g x) = 0
  rw [map_sub,map_smul,smul_eq_mul,he,mul_one,sub_self]

variable {n : ℕ} {parts : Fin n → HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie)}

/-- Each constituent has a fine label that occurs only in this constituent. -/
theorem exists_separating_label_of_imaginarySeries (hs : h.imaginarySeries.IsOrthogonalSumOf parts)
    (a : Fin n) : ∃ μ : VoganCompactType.{u,v,0} L, γ.IsFineCompactLabel Q P δ ν μ ∧
      ∀ b, μ.OccursIn (hilbertPairModule L (parts b)) ↔ a = b := by
  obtain ⟨μ,hm,ho⟩ := h.exists_fine_of_imaginarySeries hs a
  have hd := hs.pairModuleSum L
  obtain ⟨hl,hm'⟩ := h.once_of_imaginarySeries hm ((hd.occursIn_iff μ).mpr ⟨a,ho⟩)
  obtain ⟨b,_,hb⟩ := hd.unique_piece hm'
  exact ⟨μ,hl,by rwa [← (hb a).mp ho]⟩

/-- Multiplicity freeness and a length bound at the imaginary projection. -/
theorem imaginarySeries_count (hs : h.imaginarySeries.IsOrthogonalSumOf parts) :
    h.imaginarySeries.IsMultiplicityFreeSumOf parts ∧ n ≤ Nat.card (P.singularSplitGroup h.isMinimal δ) := by
  choose μ hm ho using h.exists_separating_label_of_imaginarySeries hs
  refine ⟨⟨hs,?_⟩,?_⟩
  · rintro a b ⟨e,he⟩
    exact (ho a b).mp (((ho a a).mpr rfl).of_hilbert_injection e.toContinuousLinearMap e.injective he)
  · rw [← Nat.card_fin n]
    refine h.card_le_singularSplitGroup μ hm ?_
    intro a b he
    exact (ho a b).mp (VoganCompactType.occursIn_of_equivalent he ((ho b b).mpr rfl))

/-- The split actions of singular rotations stabilizing the inducing character
bound the commutant dimension of the imaginary principal series. -/
theorem imaginarySeries_commutant_le : Module.finrank ℂ h.imaginarySeries.commutant ≤
    Nat.card (P.singularSplitGroup h.isMinimal δ) := by
  obtain ⟨n,τ,hs⟩ := h.imaginarySeries_decomposition
  obtain ⟨hm,hb⟩ := h.imaginarySeries_count hs
  rwa [hm.finrank_commutant h.imaginarySeries_unitary,Fintype.card_fin]

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
