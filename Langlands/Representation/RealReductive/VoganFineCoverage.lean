import Langlands.Representation.RealReductive.VoganFixedRootLift
import Langlands.Representation.RealReductive.VoganPrincipalEstimate
import Langlands.Representation.RealReductive.VoganInducingMultiplicity

/-! # Fine compact labels cover the inducing summands -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData.HasThetaStableData
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)
local notation "L" => Q.levi.group

theorem exists_fine_of_imaginarySeries {n : ℕ}
    {parts : Fin n → HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie)}
    (hs : h.imaginarySeries.IsOrthogonalSumOf parts) (a : Fin n) :
    ∃ μ : VoganCompactType.{u,v,0} L, γ.IsFineCompactType Q P δ ν μ ∧
      μ.OccursIn (hilbertPairModule L (parts a)) := by
  obtain ⟨μ,hm,ho⟩ := exists_compactType_of_imaginarySeries.{0,0,u,v} h hs a
  exact ⟨μ,h.fine_of_grading hm,ho⟩

/-- Choose the inducing decomposition so that each summand has a fine label. -/
theorem exists_covered_family : ∃ F : PrincipalFamily.{u,v,w} h,
    ∀ a, ∃ μ : VoganCompactType.{u,v,0} L,
      γ.IsFineCompactLabel Q P δ ν μ ∧ μ.OccursIn (F.inducing a) := by
  obtain ⟨n,parts,hs⟩ := h.imaginarySeries_decomposition
  exact h.covered_principalFamily hs (h.exists_fine_of_imaginarySeries hs)

/-- A standard family obtained using the constituents of the imaginary projection. -/
def coveredFamily : PrincipalFamily.{u,v,w} h := (exists_covered_family h).choose

theorem coveredFamily_covered (a : Fin (coveredFamily.{u,v,w} h).n) :
    ∃ μ : VoganCompactType.{u,v,0} L, γ.IsFineCompactLabel Q P δ ν μ ∧
      μ.OccursIn ((coveredFamily.{u,v,w} h).inducing a) :=
  (exists_covered_family h).choose_spec a

namespace PrincipalFamily
variable {h} (F : PrincipalFamily.{u,v,w} h)

/-- The unique inducing summand containing a specified fine label. -/
def inducingIndex {μ : VoganCompactType.{u,v,0} L} (hm : γ.IsFineCompactLabel Q P δ ν μ) : Fin F.n :=
  (hm.unique_inducing_piece F.decomposition).choose

theorem inducingIndex_once {μ : VoganCompactType.{u,v,0} L} (hm : γ.IsFineCompactLabel Q P δ ν μ) :
    μ.OccursOnceIn (F.inducing (F.inducingIndex hm)) :=
  (hm.unique_inducing_piece F.decomposition).choose_spec.1

theorem inducingIndex_iff {μ : VoganCompactType.{u,v,0} L} (hm : γ.IsFineCompactLabel Q P δ ν μ)
    (a : Fin F.n) : μ.OccursIn (F.inducing a) ↔ F.inducingIndex hm = a :=
  (hm.unique_inducing_piece F.decomposition).choose_spec.2 a

theorem inducingIndex_congr {μ μ' : VoganCompactType.{u,v,0} L}
    (hm : γ.IsFineCompactLabel Q P δ ν μ) (hm' : γ.IsFineCompactLabel Q P δ ν μ')
    (he : μ.IsEquivalent μ') : F.inducingIndex hm = F.inducingIndex hm' :=
  (F.inducingIndex_iff hm _).mp (VoganCompactType.occursIn_of_equivalent he
    ((F.inducingIndex_iff hm' _).mpr rfl))

end PrincipalFamily

/-- Any complete list of fine labels maps onto the chosen inducing family. -/
theorem inducingIndex_surjective {n : ℕ} {f : Fin n → VoganCompactType.{u,v,0} L}
    (hf : ∀ i, γ.IsFineCompactLabel Q P δ ν (f i))
    (hc : ∀ μ : VoganCompactType.{u,v,0} L, γ.IsFineCompactLabel Q P δ ν μ → ∃ i, (f i).IsEquivalent μ) :
    Function.Surjective (fun i => (coveredFamily.{u,v,w} h).inducingIndex (hf i)) := by
  intro a
  obtain ⟨μ,hm,ho⟩ := h.coveredFamily_covered a
  obtain ⟨i,he⟩ := hc μ hm
  exact ⟨i,((coveredFamily h).inducingIndex_iff (hf i) a).mp
    (VoganCompactType.occursIn_of_equivalent he ho)⟩

end Langlands.RealReductive.VoganCharacterData.HasThetaStableData
