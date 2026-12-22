import Langlands.Endoscopy.Real.ProductRealEllipticWeights
import Langlands.Endoscopy.Parameter.ParameterConjugationProof

/-! # Identifying an even orthogonal L-section by the projected Weil trace -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix CM Cartan

universe u
variable {m n : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {γ : LRep .archimedean RealWeil n}

private theorem toGL_action (φ : OrthogonalSection m χ) (w : RealWeil) (x : EvenOrthogonal.Space m ℂ) :
    (orthogonalBasis m).equivFun ((φ.toFull w).val x) =
      (φ.toGL w).val *ᵥ (orthogonalBasis m).equivFun x := by
  let B := orthogonalBasis m
  let T := (GeneralLinearGroup.toLin' B).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (EvenOrthogonal.Space m ℂ))
  have he : T (φ.toGL w) = (φ.toFull w).val := T.apply_symm_apply _
  rw [← he]
  exact B.equivFun.apply_symm_apply _

theorem IsOrthogonalImage.admissible (h : IsOrthogonalImage φ.toFull γ) :
    IsL (k := .archimedean) (W := RealWeil) φ.toGL := by
  have hn := h.degree
  subst n
  obtain ⟨e,he⟩ := h
  let b := (orthogonalBasis m).equivFun
  let g : ComplexGL (2 * (m + 1)) := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans e))
  have hg (w : RealWeil) : g * φ.toGL w = γ.val w * g := by
    apply GeneralLinearGroup.toLin.injective
    rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
      GeneralLinearGroup.toLin.apply_symm_apply _]
    apply Units.ext
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := b.surjective y
    change e (b.symm ((φ.toGL w).val *ᵥ b x)) = (γ.val w).val *ᵥ e (b.symm (b x))
    have hb : b ((φ.toFull w).val x) = (φ.toGL w).val *ᵥ b x := toGL_action φ w x
    rw [← hb, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, he]
  exact ((parameterConjugation .archimedean RealWeil _).1 φ.toGL γ.val g hg).2.2.2.2.mpr γ.property

private theorem degree_at_one (h : trace (φ.toGL 1).val = weilTrace γ 1) : n = 2 * (m + 1) := by
  simp only [weilTrace, map_one, Units.val_one, trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

theorem IsOrthogonalImage.iff_trace : IsOrthogonalImage φ.toFull γ ↔
    IsL (k := .archimedean) (W := RealWeil) φ.toGL ∧
      ∀ w, trace (φ.toGL w).val = weilTrace γ w := by
  constructor
  · intro h
    have hn := h.degree
    subst n
    exact ⟨h.admissible, fun w => congrFun (weilTrace_congr ((toGL φ h.admissible).class_eq h)) w⟩
  · rintro ⟨hφ,h⟩
    have hn := degree_at_one (h 1)
    subst n
    exact (toGL φ hφ).congr (weilTrace_iff.mp (funext h))

variable {s : Shape} {k : s.I → ℕ} {x : RealSum} {D : RealData.{u} s}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil s.NO}

/-- The standard character of the admissible section is the even angular
projection of the entire real sum, on both components of the Weil group. -/
def MatchesOrthogonal (x : RealSum) (φ : OrthogonalSection m χ) : Prop :=
  IsL (k := .archimedean) (W := RealWeil) φ.toGL ∧ ∀ w, trace (φ.toGL w).val =
    (sumWeilTrace x w + sumWeilTrace x (minusOne * w)) / 2

theorem AngularFactors.matches_iff (ha : AngularFactors s x α β) :
    MatchesOrthogonal x φ ↔ IsOrthogonalImage φ.toFull β := by
  have hp (hn : s.NO = 2 * (m + 1)) (w : RealWeil) :
      (sumWeilTrace x w + sumWeilTrace x (minusOne * w)) / 2 = weilTrace β w := by
    rw [ha.project, show s.NO % 2 = 0 by omega, pow_zero, one_mul]
  constructor
  · rintro ⟨hφ,h⟩
    have h1 := h 1
    rw [ha.project, map_one (realMark s.eta), Units.val_one, one_pow, one_mul] at h1
    have hn := degree_at_one h1
    exact IsOrthogonalImage.iff_trace.mpr ⟨hφ,fun w => (h w).trans (hp hn w)⟩
  · intro h
    obtain ⟨hφ,ht⟩ := IsOrthogonalImage.iff_trace.mp h
    exact ⟨hφ,fun w => (ht w).trans (hp h.degree w).symm⟩

theorem MatchesOrthogonal.degree (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    s.NO = 2 * (m + 1) := by
  obtain ⟨_,_,ha⟩ := hx.angularFactors
  exact (ha.matches_iff.mp h).degree

namespace Cartan.TorusCocycle

variable (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) {f : EllipticLift m χ}
  (hf : IsEllipticLift f) (hx : Discrete D x k)

include hx in
theorem composed_matches_iff : MatchesOrthogonal x (c.composed hn hf) ↔
    ∃ e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  obtain ⟨_,_,ha⟩ := hx.angularFactors
  rw [ha.matches_iff, ← c.lift_class_iff hx ha]
  exact ⟨fun h => (c.composed_image hn hf).class_eq h, (c.composed_image hn hf).congr⟩

include hx in
theorem weights_match {e : Index s → ℤ} (he : SignedSpectrum x e) :
    MatchesOrthogonal x ((ofWeights e).composed hn hf) :=
  ((ofWeights e).composed_matches_iff hn hf hx).mpr ⟨e,(cohomologous_iff _ _).mpr rfl,he⟩

include hn hx in
theorem exists_matching (hj : χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1)) :
    ∃ f : EllipticLift m χ, ∃ hf : IsEllipticLift f, Function.Injective f ∧
      (∀ y, (f (ellipticOuter m y)).left = EvenOrthogonal.dualAction m (-1) (f y).left) ∧
      ∀ e : Index s → ℤ, SignedSpectrum x e → MatchesOrthogonal x ((ofWeights e).composed hn hf) := by
  obtain ⟨f,hf,hi,ho⟩ := realTorusLift m χ hj
  exact ⟨f,hf,hi,ho,fun _ he => weights_match hn hf hx he⟩

end Cartan.TorusCocycle

theorem Discrete.exists_matching_section (hx : Discrete D x k) (hn : s.NO = 2 * (m + 1))
    (hj : χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1)) : ∃ φ : OrthogonalSection m χ, MatchesOrthogonal x φ := by
  obtain ⟨_,_,_,_,h⟩ := TorusCocycle.exists_matching hn hx hj
  exact ⟨_,h _ (hx.chamber.ordered_spectrum hx)⟩

end Langlands.Endoscopy.Real.ProductGlobalization
