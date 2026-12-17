import Langlands.Representation.RealReductive.VoganPhaseDifferential
import Langlands.Representation.RealReductive.VoganFineCoverage

/-! # Grading bounds for all fine compact labels -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Pull back the estimate through an equivalence of compact differentials
covering compatible Lie algebra automorphisms. -/
theorem VoganCompactType.MeetsGradingBound.pullback
    {μ : VoganCompactType.{u,v,w} R} {μ' : VoganCompactType.{u,v,w'} R}
    (hb : μ'.MeetsGradingBound.{k,r})
    (a : R.kAlgebra ≃ₗ⁅ℂ⁆ R.kAlgebra) (b : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra)
    (e : μ.module.Space ≃ₗ[ℂ] μ'.module.Space) (ha : ∀ x : R.kAlgebra, b x.val = (a x).val)
    (he : ∀ x z, e (μ.module.lieAction x z) = μ'.module.lieAction (a x) (e z)) :
    μ.MeetsGradingBound.{k,r} := by
  intro x hd _ _ _ _ hq _ _ _ _ hL y _ hy z hz
  have hd' : (a x).val ∈ derivedSeries ℂ R.complexLieAlgebra 1 := by
    rw [← ha]
    apply LieIdeal.derivedSeries_map_le (f := b.toLieHom) 1
    exact LieIdeal.mem_map (f := b.toLieHom) hd
  have hL' := hL.map b
  change IsRealAdBasis (b x.val) _ _ at hL'
  rw [ha] at hL'
  apply hb _ hd' (hq.map a) hL' (e y) Submodule.mem_top ((map_ne_zero_iff _ e.injective).mpr hy) z
  rw [← he,hz,map_smul]

namespace VoganCharacterData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
local notation "L" => Q.levi.group

namespace HasThetaStableData
variable (h : γ.HasThetaStableData Q P δ ν)

set_option maxHeartbeats 700000 in
theorem exists_gradingLabel : ∃ μ : VoganCompactType.{u,v,0} L,
    γ.IsFineCompactLabel Q P δ ν μ ∧ μ.MeetsGradingBound.{0,0} ∧
      μ.OccursIn (hilbertPairModule L h.imaginarySeries) := by
  let σ := HilbertRepresentation.ofCharacter δ h.continuous_character
  have : Nontrivial σ.Space := (HilbertRepresentation.isIrreducible_ofCharacter δ h.continuous_character).1
  have hn : Nontrivial h.imaginarySeries.Space := P.nontrivial_normalizedInduction σ (P.imaginaryProjection ν)
  obtain ⟨μ,hm,ho⟩ := HilbertRepresentation.HasImaginaryParameter.exists_compactType_of_embedding.{0,0}
    h.imaginarySeries_parameter h.imaginarySeries_unitary (τ := h.imaginarySeries) LinearIsometry.id
    (fun _ _ => rfl) hn
  refine ⟨μ,?_,hm,ho⟩
  obtain ⟨f,hf⟩ := ho
  obtain ⟨e⟩ := ParabolicPair.exists_characterEvaluation h.isMinimal (π := h.imaginarySeries)
    (P.isNormalizedInduction_normalizedInduction (P.imaginaryProjection ν) σ)
    (isHarishChandraModel_hilbertPairModule L h.imaginarySeries)
  obtain ⟨x,hx,he⟩ := e.exists_eigenvector h.continuous_character hf
  refine ⟨h.fine_of_grading hm,x,?_,fun m => ⟨P.mem_maximalCompact_of_mem_zeroLeviSubgroup h.isMinimal m.property,
    (P.mem_inducingCharacterSpace h.isMinimal δ μ).mp hx m⟩⟩
  rintro rfl
  rw [map_zero,map_zero] at he
  exact zero_ne_one he

/-- A reference fine compact label obtained from the imaginary principal series. -/
def gradingLabel : VoganCompactType.{u,v,0} L := h.exists_gradingLabel.choose

theorem gradingLabel_spec : γ.IsFineCompactLabel Q P δ ν h.gradingLabel ∧
    h.gradingLabel.MeetsGradingBound.{0,0} ∧
    h.gradingLabel.OccursIn (hilbertPairModule L h.imaginarySeries) := h.exists_gradingLabel.choose_spec

end HasThetaStableData

namespace IsFineCompactLabel
variable {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)

include h in
/-- The unitary grading estimate holds for every fine label with the given inducing data. -/
theorem meetsGradingBound : μ.MeetsGradingBound.{0,0} := by
  obtain ⟨h',hb,_⟩ := h.1.1.gradingLabel_spec
  obtain ⟨C⟩ := h.exists_normalizerComparison h'
  exact hb.pullback (C.direction.compactLieTwist h.1.1.isMinimal) C.direction.lieTwist C.equiv
    (fun _ => rfl) C.lie

end IsFineCompactLabel
end VoganCharacterData
end Langlands.RealReductive
