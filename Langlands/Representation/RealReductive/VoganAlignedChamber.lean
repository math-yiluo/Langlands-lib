import Langlands.Representation.RealReductive.VoganFullChamber
import Langlands.Representation.RealReductive.VoganFullPresentation
import Langlands.Representation.RealReductive.VoganCompactDeterminant

/-! # Restriction of the cuspidal chamber to the theta-stable Levi -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R)
  (hp : P.splitPart = γ.cartan.ambientSplitLie)

local notation "L" => γ.thetaParabolic.levi.group

/-- The minimal pair in the theta-stable Levi using the original split part
and the original regular element. -/
def alignedPair : ParabolicPair (L) where
  splitPart := P.splitPart
  splitPart_le := by rw [hp,← γ.initialPair_splitPart]; exact γ.initialPair.splitPart_le
  dagger_eq := by rw [γ.thetaParabolic.levi.dagger_eq]; exact P.dagger_eq
  commute := P.commute
  mem_splitPart := by rw [hp,← γ.initialPair_splitPart]; exact γ.initialPair.mem_splitPart
  regular := P.regular
  regular_mem := P.regular_mem
  regular_spec Y hY := P.regular_spec Y (γ.thetaParabolic.levi.lie_le hY)

local notation "B" => γ.alignedPair P hp

theorem alignedPair_isMinimal : (B).IsMinimal := γ.splitPair_minimal (B) hp

theorem alignedPair_rootSpace (α : Module.Dual ℝ P.splitPart) :
    (B).rootSpace α = P.rootSpace α ⊓ (L).lieAlgebra.toSubmodule := by
  ext X
  erw [(B).mem_rootSpace,Submodule.mem_inf,P.mem_rootSpace]
  exact ⟨fun ⟨hx,h⟩ => ⟨⟨γ.thetaParabolic.levi.lie_le hx,h⟩,hx⟩,
    fun ⟨⟨_,h⟩,hx⟩ => ⟨hx,h⟩⟩

theorem alignedPair_positiveRoots : (B).positiveRoots ⊆ P.positiveRoots := by
  intro α ha
  refine ⟨⟨ha.1.1,ne_bot_of_le_ne_bot ha.1.2 ?_⟩,ha.2⟩
  erw [γ.alignedPair_rootSpace P hp α]
  exact inf_le_left

theorem alignedPair_nilradical : (B).nilradical ≤ P.nilradical := by
  refine iSup₂_le fun α ha => ?_
  erw [γ.alignedPair_rootSpace P hp α]
  exact inf_le_left.trans (P.rootSpace_le_nilradical (γ.alignedPair_positiveRoots P hp ha))

/-- Restriction of the compact inducing character through the zero Levi embedding. -/
def alignedCompactMap : (B).zeroLeviSubgroup →* γ.cartan.compactSubgroup where
  toFun m := ⟨m.1,by
    rw [← γ.splitPair_zeroLevi (B) hp]
    exact ⟨m.val,m.prop,rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def alignedCharacter : (B).zeroLeviSubgroup →* ℂˣ :=
  γ.inducingCompactCharacter.comp (γ.alignedCompactMap P hp)

theorem alignedPair_data (ν : P.ComplexDual) (hv : γ.HasSplitExponent P.splitPart ν)
    (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0) :
    γ.HasThetaStableData γ.thetaParabolic (B) (γ.alignedCharacter P hp) ν := by
  refine ⟨γ.thetaParabolic_hasRootGeometry,γ.cartan_mem_levi γ.thetaParabolic_hasRootGeometry,
    ?_,γ.zeroLevi_abelian (B) hp,γ.splitPair_zeroLevi (B) hp,?_,hv,
    ?_,γ.shiftedWeight_derived,γ.inducingCompactCharacter,?_,γ.hasCompactCharacter⟩
  · change ∀ X : (L).lieAlgebra, X ∈ (L).pSpace →
      (∀ H ∈ P.splitPart, Commute (X : 𝔸) H) → (X : 𝔸) ∈ P.splitPart
    rw [hp]
    exact γ.split_maximal
  · exact γ.continuous_inducingCompactCharacter.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · intro α ha
    exact ⟨(B).exists_isTraceDual_of_linearForm α,hn α (γ.alignedPair_positiveRoots P hp ha)⟩
  · exact fun m t he => congrArg γ.inducingCompactCharacter
      (Subtype.ext he : γ.alignedCompactMap P hp m = t)

end VoganCharacterData

namespace CuspidalInductionStages
variable {γ : VoganCharacterData R} {P : ParabolicPair R}
  {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  (d : CuspidalInductionStages P δ ν) (h : γ.HasCuspidalData P δ ν)

/-- The two inducing data use the same regular element even when the real
part of the full exponent lies on a wall. -/
theorem aligned_data :
    γ.HasThetaStableData γ.thetaParabolic
      (γ.alignedPair d.fullParabolic (d.full_hasSplitExponent h.1).choose)
      (γ.alignedCharacter d.fullParabolic (d.full_hasSplitExponent h.1).choose) d.fullExponent :=
  γ.alignedPair_data d.fullParabolic _ d.fullExponent (d.full_hasSplitExponent h.1) d.full_nonpositive

end CuspidalInductionStages
end Langlands.RealReductive
