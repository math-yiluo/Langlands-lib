import Langlands.Endoscopy.GenericIntertwining.ComponentModel
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.Endoscopy.CoTempered.AlmostSupercuspidal

/-! # Normalized parabolic functors on an open component -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GenericIntertwining GenericIntertwining.Component

universe u v

/-- Forget the product coordinates. -/
abbrev ClassicalLevi.par {G E : Type u} [Group G] [TopologicalSpace G]
    [Field E] [TopologicalSpace E] {P : Subgroup G} (L : ClassicalLevi E P) : Parabolic G :=
  ⟨P, L.M, L.U, L.decomp, L.closed⟩

namespace ComponentFunctors
variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
  {D : Parabolic G} (hN : D.N ≤ H)

/-- Restriction on the Levi, in the subgroup of the smaller ambient group. -/
abbrev res (σ : SmoothRep.{0,u,v} ℂ D.M) : SmoothRep.{0,u,v} ℂ (part hN).M :=
  SmoothRep.of (leviPart hN σ.representation)
    (isSmooth_comp _ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) σ.isSmooth)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
    (ho : IsOpen (H : Set G))

include ho in
/-- The action of the smaller Levi on the radical has the original Haar modulus. -/
theorem modulus (m : (part hN).M) :
    HaarModulus.closedRestrictCharacter (part hN).N (part hN).closed (part hN).M
        (part hN).split.levi_le_normalizer m =
      HaarModulus.closedRestrictCharacter D.N D.closed D.M D.split.levi_le_normalizer
        (H.subtype.subgroupComap D.M m) :=
  closedNormalizerCharacter_subgroupOf_of_mem H D.N (H.isClosed_of_isOpen ho)
    D.closed hN m.val (D.split.levi_le_normalizer m.property)
    ((part hN).split.levi_le_normalizer m.property)

include ho in
theorem inverseHalf (m : (part hN).M) :
    HaarModulus.closedInverseHalfCharacter (part hN).N (part hN).closed (part hN).M
        (part hN).split.levi_le_normalizer m =
      HaarModulus.closedInverseHalfCharacter D.N D.closed D.M D.split.levi_le_normalizer
        (H.subtype.subgroupComap D.M m) := by
  unfold HaarModulus.closedInverseHalfCharacter Jacquet.inverseHalfCharacter
    Jacquet.complexCharacter Jacquet.positiveHalfCharacter
  simp only [MonoidHom.inv_apply, MonoidHom.comp_apply]
  rw [modulus hN ho m]

/-- The comparison keeps vector representatives on the two coinvariant spaces. -/
def jacquet (ho : IsOpen (H : Set G)) (π : SmoothRep.{0,u,v} ℂ G) :
    Representation.Equiv
      ((jacquetFunctor (part hN).split (part hN).closed).obj
        (SmoothRep.restrictSubgroup H π)).representation
      (leviPart hN ((jacquetFunctor D.split D.closed).obj π).representation) :=
  let t := Jacquet.Localization.transportEquiv
    (π.representation.comp H.subtype) π.representation (part hN).N D.N 1 1
    (Subgroup.subgroupOfEquivOfLe hN) (LinearEquiv.refl ℂ π)
    (fun _ _ => rfl) (fun _ => rfl)
  Representation.Equiv.mk t (fun m => by
    apply Jacquet.Localization.hom_ext
    ext v
    change t (((HaarModulus.closedInverseHalfCharacter (part hN).N (part hN).closed
      (part hN).M (part hN).split.levi_le_normalizer m : ℂˣ) : ℂ) •
      Jacquet.Localization.mk (π.representation.comp H.subtype) (part hN).N 1
        (π.representation m.val.val v)) = _
    rw [inverseHalf hN ho m, map_smul]
    rfl)

@[simp] theorem jacquet_mk (π : SmoothRep.{0,u,v} ℂ G) (v : π) :
    jacquet hN ho π (Jacquet.Localization.mk (π.representation.comp H.subtype) (part hN).N 1 v) =
      Jacquet.Localization.mk π.representation D.N 1 v := rfl

variable {ε : G} (r : Reflection H ε)

/-- If the parabolic meets the other component, restriction is one induction. -/
def covered (r : Reflection H ε) (ho : IsOpen (H : Set G)) (hP : ¬ D.P ≤ H)
    (σ : SmoothRep.{0,u,v} ℂ D.M) :
    Representation.Equiv
      (((normalizedInductionFunctor D.split D.closed).obj σ).representation.comp H.subtype)
      ((normalizedInductionFunctor (part hN).split (part hN).closed).obj (res hN σ)).representation :=
  restrictEquiv hN r ho hP (Representation.Equiv.refl (leviPart hN σ.representation))

include ho in
/-- The coefficient action inside the subgroup includes the positive half-modulus. -/
theorem inducing (hP : D.P ≤ H) (σ : SmoothRep.{0,u,v} ℂ D.M) :
    (inducingRepresentation D.split D.closed σ).comp
      (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom =
    inducingRepresentation (part hN).split (part hN).closed (res hN σ) := by
  ext p v
  change (D.half.toMonoidHom (H.subtype.subgroupComap D.P p) : ℂ) •
      σ.representation (D.split.projection (H.subtype.subgroupComap D.P p)) v =
    ((part hN).half.toMonoidHom p : ℂ) • σ.representation
      (H.subtype.subgroupComap D.M ((part hN).split.projection p)) v
  rw [part_projection hN, part_half hN ho]

set_option maxHeartbeats 900000 in
include r ho in
/-- For a parabolic contained in the subgroup we get the connected induction
and its translate by the reflection. -/
theorem contained (hP : D.P ≤ H) (σ : SmoothRep.{0,u,v} ℂ D.M) :
    let A := ((normalizedInductionFunctor D.split D.closed).obj σ).representation
    let B := ((normalizedInductionFunctor (part hN).split (part hN).closed).obj
      (res hN σ)).representation
    ∃ j : B.IntertwiningMap (A.comp H.subtype), Tempered.ConjugatePieces H ε A B j := by
  let τ := inducingRepresentation D.split D.closed σ
  have aux (τ' : Representation ℂ (D.P.subgroupOf H) σ)
      (he : τ.comp (Subgroup.subgroupOfEquivOfLe hP).toMonoidHom = τ') :
      ∃ j : (Induction.smoothInduced _ τ').IntertwiningMap
        ((Induction.smoothInduced D.P τ).comp H.subtype),
        Tempered.ConjugatePieces H ε (Induction.smoothInduced D.P τ)
          (Induction.smoothInduced _ τ') j := by
    subst τ'
    exact ⟨_, r.stage_pieces ho hP τ⟩
  exact aux _ (inducing hN ho hP σ)

end ComponentFunctors
end Langlands.Endoscopy.CoTempered
