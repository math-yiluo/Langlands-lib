import Langlands.Endoscopy.Classification.LocalPacketTemperedness
import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Classification.StandardDescentProof
import Langlands.Endoscopy.Classification.StagedInduction

/-! # Standard-degree induction with temperedness on torus components -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Packet Parameter

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The character on the support must pull back to the specified pairing. -/
def ComponentTemperedSubset (x : Key K) : Prop :=
  (∀ c ∈ (B.packet x).Support, (B.group x).ComponentTempered c) ∧
    Function.Bijective (B.packet x).toSupport ∧
      ∃ χ : (B.packet x).Support → AddChar (B.P x).family.Full ℂ,
        ∀ j, χ ((B.packet x).toSupport j) = (B.packet x).pairing j

theorem componentSubset_iff (x : Key K) : B.ComponentTemperedSubset x ↔
    (B.packet x).MultiplicityFree ∧ B.ComponentTemperedMembers x := by
  constructor
  · rintro ⟨ht, hb, _⟩
    exact ⟨fun j k e => hb.1 (Subtype.ext e), fun j => ht _ ((B.packet x).toSupport j).property⟩
  · rintro ⟨hi, ht⟩
    have hb : Function.Bijective (B.packet x).toSupport := by
      refine ⟨fun _ _ e => hi (congrArg Subtype.val e), ?_⟩
      rintro ⟨_, j, rfl⟩
      exact ⟨j, rfl⟩
    let e := Equiv.ofBijective _ hb
    refine ⟨?_, hb, fun c => (B.packet x).pairing (e.symm c), ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact ht j
    · exact fun j => congrArg (B.packet x).pairing (e.symm_apply_apply j)

theorem componentMembers_iff_of_not_abelianIndexTwo (x : Key K)
    (h : ¬ (B.group x).AbelianIndexTwo) : B.ComponentTemperedMembers x ↔ B.TemperedMembers x :=
  forall_congr' fun _ => (B.group x).componentTempered_iff_modCenter h _

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- Keep all comparisons and packet relations on the same local system. -/
def componentClaims : Claims W :=
  { L.claims C with
    temperedMembers := fun G ψ => (L.table G.extension).ComponentTemperedMembers (G.key ψ) }

/-- Hypothesis 5.1.1 with the component criterion on packet labels. -/
def ComponentTemperedInput (G : Index (Quadratic W)) : Prop :=
  ∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    L.Character H φ ∧ (L.table H.extension).ComponentTemperedSubset (H.key φ)

/-- The restricted comparison and tempered step for all groups of this degree. -/
structure ComponentEarly (G : Index (Quadratic W)) : Prop where
  restricted : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.componentClaims C).Below H → C.restricted H
  tempered : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.componentClaims C).Below H → C.restricted H → ∀ φ, H.Tempered φ →
      L.Relations H φ ∧ ((L.table H.extension).packet (H.key φ)).MultiplicityFree ∧
        (L.table H.extension).ComponentTemperedMembers (H.key φ)

theorem componentHypothesis511_iff (G : Index (Quadratic W)) :
    (L.componentClaims C).Hypothesis511 G ↔ L.ComponentTemperedInput G := by
  constructor
  · intro h H le φ ht
    obtain ⟨hc, hm⟩ := h H le φ ht
    exact ⟨hc, ((L.table H.extension).componentSubset_iff (H.key φ)).2 hm⟩
  · intro h H le φ ht
    obtain ⟨hc, hm⟩ := h H le φ ht
    exact ⟨hc, ((L.table H.extension).componentSubset_iff (H.key φ)).1 hm⟩

theorem componentHypothesis1104_iff (G : Index (Quadratic W)) :
    (L.componentClaims C).Hypothesis1104 G ↔ L.PacketInput G := Iff.rfl

/-- Only the early steps are used at the current degree. -/
theorem componentBoundary (G : Index (Quadratic W))
    (below : (L.componentClaims C).Below G) (early : L.ComponentEarly C G) :
    L.PacketInput G ∧ (L.componentClaims C).LeviPackets G ∧ L.ComponentTemperedInput G := by
  let A := L.componentClaims C
  have stage (H : Index (Quadratic W)) (le : H.degree ≤ G.degree) : A.TemperedStage H := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact (below H lt).2.1
    · have lower : A.Below H := fun J hj => below J (Nat.lt_of_lt_of_eq hj eq)
      exact early.tempered H eq lower (early.restricted H eq lower)
  have smaller : A.SmallerPackets G := by
    intro H lt
    obtain ⟨_, _, _, _, _, _, _, allH, _⟩ := below H lt
    exact allH
  refine ⟨⟨fun ψ ht => (stage G le_rfl ψ ht).1, smaller⟩, fun M =>
    smaller M.residual ((standardDescent (Quadratic W)).2 G M).1, ?_⟩
  apply (L.componentHypothesis511_iff C G).mp
  intro H le φ ht
  obtain ⟨⟨hc, _⟩, members⟩ := stage H le φ ht
  exact ⟨hc, members⟩

theorem componentConclusion (steps : (L.componentClaims C).Steps) (G : Index (Quadratic W)) :
    (L.componentClaims C).Conclusion G :=
  stagedInduction W (standardDescent (Quadratic W)) _ steps G

end LocalSystem
end Langlands.Endoscopy.Classification
