import Langlands.Representation.Aubert.General.FaceRadical
import Langlands.Representation.Induction.SmoothSplitStages
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.ConjugateParabolic

/-! # Evaluation in stages for conjugated parabolics -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.General.FaceStage
open Induction
variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [IsTopologicalGroup B]
  {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))
  (b : B ≃ₜ* M) (n : G) (R : Subgroup B) (T : Subgroup G) (ht : IsProduct N b n R T)

/-- Projection from the coarse parabolic into the Levi coordinates. -/
def project : Q →* B := b.symm.toMonoidHom.comp h.projection

/-- The Levi coordinates give a section of the projection. -/
def sectionHom : B →* Q := (Subgroup.inclusion h.levi_le).comp b.toMonoidHom

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [IsTopologicalGroup B] in
theorem project_section (y : B) : project h b (sectionHom h b y) = y := by
  change b.symm (h.projection ⟨(b y : G), h.levi_le (b y).property⟩) = _
  rw [h.projection_levi, b.symm_apply_apply]

/-- Conjugated fine parabolic in the coarse parabolic's coordinates. -/
def conjugate : Subgroup G := T.comap (MulAut.conj n).symm.toMonoidHom

/-- Conjugation identifies the fine parabolic with this subgroup. -/
def conjugateEquiv : T ≃* conjugate n T :=
  (conjugationEquiv n (M := T) (N := conjugate n T) (fun _ => Iff.rfl)).symm.toMulEquiv

include h ht in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [IsTopologicalGroup B] in
theorem conjugate_le : conjugate n T ≤ Q := by
  intro x hx
  obtain ⟨v, u, rfl⟩ := (ht x).mp hx
  exact Q.mul_mem (h.levi_le (b v).property) (h.unipotent_le u.property)

include h ht in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [IsTopologicalGroup B] in
theorem mem_conjugate (x : Q) : (x : G) ∈ conjugate n T ↔ project h b x ∈ R := by
  refine (ht x).trans ⟨?_, ?_⟩
  · rintro ⟨v, u, he⟩
    have hp : h.projection x = b v := (h.projection_eq_iff _ _).mpr (by rw [he]; simp)
    change b.symm (h.projection x) ∈ R
    rw [hp, b.symm_apply_apply]
    exact v.property
  · intro hv
    refine ⟨⟨project h b x, hv⟩, ⟨_, h.projection_inv_mul_mem x⟩, ?_⟩
    change (x : G) = (b (b.symm (h.projection x)) : G) * _
    rw [b.apply_symm_apply, mul_inv_cancel_left]

/-- The projection from the fine parabolic, after conjugation, to the inner one. -/
def fineProject : T →* R :=
  (splitStagesProjection (conjugate_le h b n R T ht) (project h b)
    (mem_conjugate h b n R T ht)).comp (conjugateEquiv n T).toMonoidHom

/-- Coarse half modulus expressed on the chosen Levi group. -/
def half : SmoothCharacter ℂ B where
  toMonoidHom := (HaarModulus.closedHalfCharacter N hc M h.levi_le_normalizer).comp b.toMonoidHom
  isOpen_ker := (HaarModulus.isOpen_ker_closedHalfCharacter N hc M h.levi_le_normalizer).preimage
    b.continuous

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ R V)
  (hδ : IsUnimodularModulus N hc) (hp : Continuous h.projection)

/-- Coefficient on the coarse parabolic for the outer normalized induction. -/
abbrev outerCoeff := Langlands.twist (HaarModulus.closedHalfCharacter N hc Q h.le_normalizer)
  ((smoothInduced R σ).comp (project h b))

/-- The inner inducing coefficient twisted by the outer half modulus. -/
abbrev innerCoeff := Langlands.twist ((half h hc b).toMonoidHom.comp R.subtype) σ

private def twistEquiv : (outerCoeff h hc b R σ).Equiv
    ((smoothInduced R (innerCoeff h hc b R σ)).comp (project h b)) where
  toLinearEquiv := (smoothInductionTwistEquiv R (half h hc b) σ).toLinearEquiv
  isIntertwining' q := by
    have he : (half h hc b).toMonoidHom (project h b q) =
        HaarModulus.closedHalfCharacter N hc Q h.le_normalizer q := by
      change HaarModulus.closedHalfCharacter N hc M h.levi_le_normalizer
        (b (b.symm (h.projection q))) = _
      rw [b.apply_symm_apply, closedHalfCharacter_eq_comp_projection h hc hδ]
      rfl
    have eq : outerCoeff h hc b R σ q =
        Langlands.twist (half h hc b).toMonoidHom (smoothInduced R σ) (project h b q) := by
      apply LinearMap.ext
      intro f
      change (HaarModulus.closedHalfCharacter N hc Q h.le_normalizer q : ℂ) • smoothInduced R σ (project h b q) f =
        ((half h hc b).toMonoidHom (project h b q) : ℂ) • smoothInduced R σ (project h b q) f
      rw [he]
    rw [eq]
    exact (smoothInductionTwistEquiv R (half h hc b) σ).isIntertwining' (project h b q)

/-- Equivalence by evaluating the inner section at the identity, after left
translation of the outer section. -/
def flatten : (smoothInduced Q (outerCoeff h hc b R σ)).Equiv
    (smoothInduced T ((innerCoeff h hc b R σ).comp (fineProject h b n R T ht))) := by
  let ρ := innerCoeff h hc b R σ
  let τ := ρ.comp (splitStagesProjection (conjugate_le h b n R T ht) (project h b)
    (mem_conjugate h b n R T ht))
  let e := conjugateEquiv n T
  let E := conjugateSmoothInducedEquiv (σ := τ.comp e.toMonoidHom) (τ := τ) n e
    (fun _ => rfl) (fun _ => rfl)
  have hp' : Continuous (project h b) := b.symm.continuous.comp hp
  have hs : Continuous (sectionHom h b) := by
    exact (continuous_subtype_val.comp b.continuous).subtype_mk _
  exact (smoothInducedEquiv Q (twistEquiv h hc b R σ hδ)).trans
    ((smoothSplitStagesEquiv (conjugate_le h b n R T ht) (project h b)
      (mem_conjugate h b n R T ht) hp' (sectionHom h b) hs (project_section h b) ρ).symm.trans E.symm)

theorem flatten_eval (f : SmoothFunctions Q (outerCoeff h hc b R σ)) (g : G) :
    eval T ((innerCoeff h hc b R σ).comp (fineProject h b n R T ht))
      (flatten h hc b n R T ht σ hδ hp f) g =
    eval R σ (eval Q (outerCoeff h hc b R σ) f (n * g)) 1 := by
  unfold flatten
  erw [Representation.Equiv.trans_apply, Representation.Equiv.trans_apply,
    conjugateSmoothInducedEquiv_symm_eval, smoothSplitStagesEquiv_symm_eval, smoothInducedEquiv_eval]
  change ((half h hc b).toMonoidHom 1 : ℂ) • eval R σ (eval Q (outerCoeff h hc b R σ) f (n * g)) 1 = _
  rw [map_one, Units.val_one, one_smul]

end Langlands.Aubert.General.FaceStage
