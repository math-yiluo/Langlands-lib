import Langlands.AlgebraicGeometry.NormalizationDefect.CompletedGerm
import Langlands.AlgebraicGeometry.NormalizationDefect.Sections
import Langlands.AlgebraicGeometry.Modules.AffinePushforwardBaseChange
import Langlands.AlgebraicGeometry.Modules.SectionPullbackBridge

/-! # Sections of the normalization quotient on a completed disc -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace Langlands.AlgebraicGeometry.Defect
open Modules Modules.DerivedSections Langlands.Scheme.Modules

variable {S Y Z Y' Z' D : Scheme.{u}} (y : Y ⟶ S) [IsFinite y] (ξ : Z ⟶ Y) [IsFinite ξ]

private lemma finite_iso_transport (t : D ⟶ S) :
    IsIso (pushforwardBaseChangeOf y t (pullback.snd y t) (pullback.fst y t) pullback.condition
      (normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t))) := by
  obtain ⟨e, he⟩ := NormalizationQuotient.quotient_comparison y ξ t
  have := isIso_pushforwardBaseChange_of_isAffineHom t y _ _
    (IsPullback.of_hasPullback y t) (normalizationQuotient ξ)
  rw [← transport_adjunction y ξ t e he, Adjunction.homEquiv_unit,
    ← pushforwardBaseChange_comp_pushforward_map]
  infer_instance

variable {B : Type u} [CommRing B] [IsLocalRing B] [IsLocallyNoetherian S]
  (d : Spec (.of B) ⟶ S)
  (hd : let A := S.presheaf.stalk (d (closedPoint B))
        ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B,
          ∀ a, e (algebraMap A _ a) = (Scheme.stalkClosedPointTo d).hom a)
  (hl : IsFiniteLength (S.presheaf.stalk (d (closedPoint B)))
    (stalk ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) (d (closedPoint B))))

include hd hl in
private lemma completed_pull_canonical :
    let E := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
    ∃ i : stalk E (d (closedPoint B)) ≃ Γ(normalizationQuotient (normalizationBaseChange y ξ d), ⊤),
      ∀ s : Γ(normalizationQuotient ξ, ⊤), i (E.presheaf.germ ⊤ _ trivial s) =
        pull (fst_comp_eq_normalizationBaseChange_comp_fst y ξ d) s := by
  let E := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
  obtain ⟨i, hi⟩ := completed_germ d E hd hl
  let u := normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ d)
  let a := pushforwardBaseChangeOf y d (pullback.snd y d) (pullback.fst y d) pullback.condition u
  have : IsIso a := finite_iso_transport y ξ d
  have ha : IsIso (a.app ⊤) := inferInstanceAs
    (IsIso (((Scheme.Modules.toPresheaf _).map a).app (Opposite.op ⊤)))
  refine ⟨i.trans (Equiv.ofBijective (a.app ⊤) (ConcreteCategory.bijective_of_isIso _)), fun s => ?_⟩
  change a.app ⊤ (i (E.presheaf.germ ⊤ _ trivial s)) = _
  rw [hi]
  have h := pushforwardBaseChangeOf_homEquiv y d (pullback.snd y d) (pullback.fst y d)
    pullback.condition u
  rw [Adjunction.homEquiv_unit] at h
  refine (congrArg (fun k => k.app ⊤ s) h).trans ?_
  exact pushforwardCongr_hom_app_top (pullback.condition (f := y) (g := d)) _ (u.app ⊤ s)

include hd hl in
/-- For a finite map, restriction of the quotient sections to any Cartesian
presentation over a completed local base factors through the germ at the centre.
The resulting map from the stalk is bijective when it has finite length. -/
theorem completed_pull {v : Y' ⟶ Y} {y' : Y' ⟶ Spec (.of B)} (sy : IsPullback v y' y d)
    {f : Z' ⟶ Z} {ξ' : Z' ⟶ Y'} (sz : IsPullback f ξ' ξ v) :
    let E := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
    ∃ i : stalk E (d (closedPoint B)) ≃ Γ(normalizationQuotient ξ', ⊤),
      ∀ s : Γ(normalizationQuotient ξ, ⊤), i (E.presheaf.germ ⊤ _ trivial s) = pull sz.w s := by
  obtain ⟨i, hi⟩ := completed_pull_canonical y ξ d hd hl
  let t := sz.paste_vert sy
  have h : t.isoPullback.hom ≫ normalizationBaseChange y ξ d = ξ' ≫ sy.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← fst_comp_eq_normalizationBaseChange_comp_fst,
        t.isoPullback_hom_fst_assoc, Category.assoc, sy.isoPullback_hom_fst, sz.w]
    · simp [normalizationBaseChange]
  refine ⟨i.trans (Equiv.ofBijective _ (bijective_pull h)), fun s => ?_⟩
  change pull h (i _) = _
  rw [hi, pull_comp]
  congr 1
  · exact sy.isoPullback_hom_fst
  · exact t.isoPullback_hom_fst

end Langlands.AlgebraicGeometry.Defect
