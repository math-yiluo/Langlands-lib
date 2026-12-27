import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Representation.Aubert.General.OperatorTransport
import Langlands.Representation.Aubert.CorrectedOrbitCutIntegrals
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.BruhatTits.Parabolic.QuotientCompactProof

/-! # Topology of the matched rational terminal family -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Induction
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe u i

variable {B : Type i} {G H : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H]

/-- Topological inputs for the fixed-cell comparison in removed-root coordinates. -/
structure FaceTopology (C : Aubert.General.Complex.ParabolicFamily B G) : Prop where
  countable : SecondCountableTopology G
  closed : ∀ s, IsClosed (C.P s : Set G)
  compact : ∀ s, CompactSpace (LeftQuotient (C.P s))
  continuous : ∀ s, Continuous (C.dec s).projection
  radical : ∀ s, IsLimitOfCompactSubgroups (C.U s)

namespace FaceTopology
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] in
private theorem limit {U : Subgroup G} {V : Subgroup H} (e : V ≃ₜ* U)
    (h : IsLimitOfCompactSubgroups V) : IsLimitOfCompactSubgroups U := by
  intro A ha
  obtain ⟨K, hk, hle⟩ := h _ (ha.image e.symm.continuous)
  refine ⟨K.map e.toMonoidHom, hk.image e.continuous, fun x hx => ?_⟩
  exact ⟨e.symm x, hle ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] in
private theorem reverse (e : H ≃ₜ* G) {P : Subgroup G} {Q : Subgroup H}
    (h : ∀ x, x ∈ Q ↔ e x ∈ P) (x : G) : x ∈ P ↔ e.symm x ∈ Q := by
  rw [h, e.apply_symm_apply]

theorem transport {C : Aubert.General.Complex.ParabolicFamily B G}
    {A : Aubert.General.Complex.ParabolicFamily B H}
    (E : Aubert.General.Complex.FamilyChart C A) (h : FaceTopology A) : FaceTopology C := by
  have := h.countable
  refine ⟨E.e.symm.toHomeomorph.isEmbedding.secondCountableTopology, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => ?_⟩
  · have he : (C.P s : Set G) = E.e.symm ⁻¹' (A.P s : Set H) :=
      Set.ext (reverse E.e (E.parabolic s))
    rw [he]
    exact (h.closed s).preimage E.e.symm.continuous
  · have := h.compact s
    exact (QuotientIntegration.leftQuotientHomeomorph E.e (A.P s) (C.P s)
      (fun x => (E.parabolic s x).symm)).compactSpace
  · exact GroupTransport.continuous_projection_transport (A.dec s) (C.dec s) E.e.symm
      (reverse E.e (E.parabolic s)) (reverse E.e (E.levi s)) (reverse E.e (E.radical s))
      (h.continuous s)
  · exact limit (GroupTransport.subgroupEquiv E.e (E.radical s)) (h.radical s)
end FaceTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open scoped CategoryTheory.MonObj

theorem rationalFaceTopology (R : LocalGroup.RationalChart F) : FaceTopology R.removed := by
  refine ⟨R.secondCountable, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact standardParabolic_isClosed_of_standardCocharacterStatement R.i R.ν standardCocharacter
      R.reductive R.maximal R.generic (StandardComplex.removedFamily id s)
  · exact compactSpace_leftQuotient_parabolic R.i R.ν BruhatTits.dynamicParabolicQuotientCompact
      standardCocharacter R.reductive R.maximal R.generic (StandardComplex.removedFamily id s)
  · exact continuous_standard_projection R.i R.ν standardCocharacter R.reductive R.maximal
      R.generic (StandardComplex.removedFamily id s)
  · exact standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement R.i R.ν
      standardCocharacter R.reductive R.maximal R.generic (StandardComplex.removedFamily id s)

theorem RationalRealization.Matches.faceTopology {R : RationalRealization F G}
    {C : Aubert.General.Complex.ParabolicFamily R.chart.Roots G} (m : R.Matches C) :
    FaceTopology C := (rationalFaceTopology R.chart).transport m.familyChart

end Langlands.Endoscopy.CoTempered
