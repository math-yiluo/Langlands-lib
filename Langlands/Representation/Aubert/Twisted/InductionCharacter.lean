import Langlands.Representation.Aubert.Twisted.SignedChart
import Langlands.Representation.Aubert.Twisted.NormalizedMaps
import Langlands.Representation.Aubert.Twisted.IndexTwoPieces
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.Equivalences

/-! # The component character of an assigned Levi coefficient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands.Aubert.Twisted.IndexTwo
open General Induction

variable {G : Type u} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} {M : Subgroup G}
    (D : IndexTwo K.toSubgroup) (hε : D.ε ∈ M) (δ : M →* ℂˣ)
    (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)

/-- Extend a Levi component character using the common outside involution. -/
def liftCharacter : G →* ℂˣ := D.signCharacter (δ ⟨D.ε, hε⟩ : ℂ)

theorem liftCharacter_mem {g : G} (hg : g ∈ K.toSubgroup) :
    D.liftCharacter hε δ g = 1 := D.signCharacter_mem _ hg

theorem liftCharacter_outside : D.liftCharacter hε δ D.ε = δ ⟨D.ε, hε⟩ := by
  apply Units.ext
  apply D.signCharacter_outside
  rw [← Units.val_mul, ← map_mul, show (⟨D.ε, hε⟩ : M) * ⟨D.ε, hε⟩ = 1 from
    Subtype.ext D.mul_self, map_one, Units.val_one]

include hδ in
theorem liftCharacter_restrict (m : M) : D.liftCharacter hε δ m = δ m := by
  rcases (D.levi M hε).mem_or m with hm | hm
  · exact (D.liftCharacter_mem hε δ hm).trans (MonoidHom.mem_ker.mp (hδ hm)).symm
  · apply mul_right_cancel (b := δ ⟨D.ε, hε⟩)
    have a : D.liftCharacter hε δ (m.val * D.ε) = 1 := D.liftCharacter_mem hε δ hm
    rw [map_mul, D.liftCharacter_outside] at a
    exact a.trans (by rw [← map_mul]; exact (MonoidHom.mem_ker.mp (hδ hm)).symm)

variable (z : ℂ)

/-- The exterior character together with the character of the chosen Levi extension. -/
def comparisonCharacter : G →* ℂˣ := D.signCharacter z * D.liftCharacter hε δ

theorem comparisonCharacter_trivial : K.toSubgroup ≤ (D.comparisonCharacter hε δ z).ker := by
  intro g hg
  rw [MonoidHom.mem_ker, comparisonCharacter, MonoidHom.mul_apply, D.signCharacter_mem z hg,
    D.liftCharacter_mem hε δ hg, one_mul]

theorem comparisonCharacter_outside (hz : z * z = 1) :
    (D.comparisonCharacter hε δ z D.ε : ℂ) = z * (δ ⟨D.ε, hε⟩ : ℂ) := by
  rw [comparisonCharacter, MonoidHom.mul_apply, Units.val_mul, D.signCharacter_outside z hz,
    D.liftCharacter_outside]

theorem comparisonCharacter_open :
    IsOpen ((D.comparisonCharacter hε δ z).ker : Set G) := by
  rcases D.character_eq_or _ (D.comparisonCharacter_trivial hε δ z) with e | e
  · simp [e]
  · rw [e]
    exact D.open_character K.isOpen

namespace Parabolic
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] (R : Parabolic K M)
    {B Y : SmoothRep.{0,u,v} ℂ M} (e : B.representation.Equiv (twist δ Y.representation))

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include hδ in
theorem liftCharacter_projection (p : R.P) :
    D.liftCharacter hε δ p = δ (R.dec.projection p) := by
  have h := D.liftCharacter_mem hε δ (R.inside (R.dec.projection_inv_mul_mem p))
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm.trans (D.liftCharacter_restrict hε δ hδ _)

private def inducingAssigned :
    (inducingRepresentation R.dec R.closed B).Equiv
      (twist ((D.liftCharacter hε δ).comp R.P.subtype)
        (inducingRepresentation R.dec R.closed Y)) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' p := by
    apply LinearMap.ext
    intro x
    let c := HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer p
    have h := LinearMap.congr_fun (e.isIntertwining' (R.dec.projection p)) x
    change e (B.representation (R.dec.projection p) x) =
      (δ (R.dec.projection p) : ℂ) • Y.representation (R.dec.projection p) (e x) at h
    change e ((c : ℂ) • B.representation (R.dec.projection p) x) =
      (D.liftCharacter hε δ p : ℂ) • (c : ℂ) • Y.representation (R.dec.projection p) (e x)
    rw [map_smul, h, R.liftCharacter_projection D hε δ hδ, smul_comm]

/-- Apply the assignment on coefficients and move its component character
outside normalized induction. -/
def indAssigned :
    (R.ind B).representation.Equiv (twist (D.liftCharacter hε δ) (R.ind Y).representation) :=
  (smoothInducedEquiv R.P (R.inducingAssigned D hε δ hδ e)).trans
    (smoothInductionTwistEquiv R.P
      ⟨D.liftCharacter hε δ, D.signCharacter_open _ K.isOpen⟩
      (inducingRepresentation R.dec R.closed Y)).symm

theorem indAssigned_eval (f : R.ind B) (g : G) :
    eval R.P (inducingRepresentation R.dec R.closed Y) (R.indAssigned D hε δ hδ e f) g =
      ((D.liftCharacter hε δ g)⁻¹ : ℂˣ) •
        e (eval R.P (inducingRepresentation R.dec R.closed B) f g) := rfl

theorem indAssigned_inside (f : R.ind B) (g : G) (hg : g ∈ K.toSubgroup) :
    eval R.P (inducingRepresentation R.dec R.closed Y) (R.indAssigned D hε δ hδ e f) g =
      e (eval R.P (inducingRepresentation R.dec R.closed B) f g) := by
  rw [R.indAssigned_eval, D.liftCharacter_mem hε δ hg, inv_one, one_smul]

theorem indAssigned_natural {B' Y' : SmoothRep.{0,u,v} ℂ M}
    (e' : B'.representation.Equiv (twist δ Y'.representation)) (b : B ⟶ B') (y : Y ⟶ Y')
    (h : ∀ x, e' (SmoothRep.hom b x) = SmoothRep.hom y (e x)) (f : R.ind B) :
    R.indAssigned D hε δ hδ e' (SmoothRep.hom (R.indMap b) f) =
      SmoothRep.hom (R.indMap y) (R.indAssigned D hε δ hδ e f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let x := eval R.P (inducingRepresentation R.dec R.closed B) f g
  let a : ℂ := ((D.liftCharacter hε δ g)⁻¹ : ℂˣ)
  change a • e' (SmoothRep.hom b x) = SmoothRep.hom y (a • e x)
  rw [h, map_smul]

/-- Change a signed induced target to the actual chosen extension of the
Levi dual, retaining both component factors. -/
def indAssignedIso :
    (D.signTwist z K.isOpen).obj (R.ind B) ≅ SmoothRep.twist (D.comparisonCharacter hε δ z)
      (D.comparisonCharacter_open hε δ z) (R.ind Y) :=
  SmoothRep.twistIso (D.signCharacter z) (D.signCharacter_open z K.isOpen)
    (show R.ind B ≅ SmoothRep.twist (D.liftCharacter hε δ) (D.signCharacter_open _ K.isOpen)
      (R.ind Y) from SmoothRep.mkIso (R.indAssigned D hε δ hδ e)) ≪≫
    SmoothRep.twistTwistIso _ _ _ _ (D.comparisonCharacter_open hε δ z) (R.ind Y)

theorem indAssignedIso_apply (f : R.ind B) :
    SmoothRep.equivOfIso (R.indAssignedIso D hε δ hδ z e) f =
      R.indAssigned D hε δ hδ e f := rfl

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
