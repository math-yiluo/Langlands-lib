import Langlands.Endoscopy.Real.ProductRealTorusBasis
import Langlands.Endoscopy.Real.ProductRealTorusCompare

/-! # Recovering stable orthogonal torus coordinates from the standard class -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix EvenOrthogonal CM

variable {m n : ℕ} {ρ σ : RealWeil →* full m (1 : ℂˣ)}
  {β γ : LRep .archimedean RealWeil n} {k : Fin m → ℕ}

/-- The given matrix representation realizes the orthogonal action, independently
of the enumeration and the way its dimension is written. -/
def IsOrthogonalImage (ρ : RealWeil →* full m (1 : ℂˣ))
    (β : LRep .archimedean RealWeil n) : Prop :=
  ∃ e : Space m ℂ ≃ₗ[ℂ] (Fin n → ℂ), ∀ w x, e ((ρ w).val x) = (β.val w).val *ᵥ e x

namespace IsOrthogonalImage

theorem degree (h : IsOrthogonalImage ρ β) : n = 2 * (m + 1) := by
  obtain ⟨e,_⟩ := h
  have hd := e.finrank_eq
  simp only [Space, Index, Half, Module.finrank_pi, Fintype.card_sum,
    Fintype.card_option, Fintype.card_fin] at hd
  omega

theorem toGL {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) :
    IsOrthogonalImage φ.toFull ⟨φ.toGL,hφ⟩ := by
  let B := orthogonalBasis m
  let T := (GeneralLinearGroup.toLin' B).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))
  refine ⟨B.equivFun, fun w x => ?_⟩
  have he : T (φ.toGL w) = (φ.toFull w).val := T.apply_symm_apply _
  rw [← he]
  exact B.equivFun.apply_symm_apply _

theorem class_eq (h : IsOrthogonalImage ρ β) (h' : IsOrthogonalImage ρ γ) :
    lClassOf β = lClassOf γ := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  let u := e.symm.trans f
  let g : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv u)
  refine Quotient.sound ⟨g, fun w => ?_⟩
  change g * β.val w = γ.val w * g
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  apply Units.ext
  refine LinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := e.surjective y
  change f (e.symm ((β.val w).val *ᵥ e x)) = (γ.val w).val *ᵥ f (e.symm (e x))
  rw [← he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hf]

theorem congr (h : IsOrthogonalImage ρ β) (h' : lClassOf β = lClassOf γ) :
    IsOrthogonalImage ρ γ := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := Quotient.exact h'
  change ComplexGL n at g
  let u := LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)
    (GeneralLinearGroup.toLin g)
  refine ⟨e.trans u, fun w x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he]
  have hg' : g * β.val w = γ.val w * g := hg w
  change g.val *ᵥ ((β.val w).val *ᵥ e x) = (γ.val w).val *ᵥ (g.val *ᵥ e x)
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun a : ComplexGL n => a.val *ᵥ e x) hg'

end IsOrthogonalImage

namespace Cartan.TorusCocycle

variable {s : Shape} (hn : s.NO = 2 * (m + 1)) (E : Half m ≃ Cartan.Index s)

include hn in
theorem stable_image_iff :
    IsOrthogonalImage ρ (ofWeights (stableExponent E k)).lift ↔ HasRealTorus ρ k := by
  constructor
  · rintro ⟨e,he⟩
    apply IsWeightBasis.specialize (e := e.trans (evenBasis hn E))
    intro w x i
    rw [LinearEquiv.trans_apply, he, evenBasis_action]
    rfl
  · rintro ⟨g,hg⟩
    let e := g.val.val.trans (torusPairs m)
    refine ⟨e.trans (evenBasis hn E).symm, fun w x => ?_⟩
    apply (evenBasis hn E).injective
    funext i
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [evenBasis_action, LinearEquiv.apply_symm_apply]
    exact hg w x i

variable {δ : LRep .archimedean RealWeil s.NO}

theorem stable_class_iff (h : IsOrthogonalImage ρ δ) :
    lClassOf (ofWeights (stableExponent E k)).lift = lClassOf δ ↔ HasRealTorus ρ k := by
  rw [← stable_image_iff h.degree E]
  exact ⟨fun he => h.congr he.symm, fun hi => hi.class_eq h⟩

universe u

theorem stable_spectrum_iff {D : RealData.{u} s} {x : RealSum} {l : s.I → ℕ}
    {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
    (h : IsOrthogonalImage ρ δ) (hx : Discrete D x l) (hf : AngularFactors s x α δ) :
    SignedSpectrum x (stableExponent E k) ↔ HasRealTorus ρ k := by
  rw [← stable_class_iff E h, lift_class_iff _ hx hf]
  constructor
  · exact fun he => ⟨_,(cohomologous_iff _ _).mpr rfl,he⟩
  · rintro ⟨e,he,hs⟩
    have hh := (cohomologous_ofWeights _ _).mp he
    rw [character_ofWeights] at hh
    exact (torusBase_injective hh).symm ▸ hs

end Cartan.TorusCocycle

/-- A stable zero plane lets one correct the orientation of a linear equivalence. -/
theorem IsOrthogonalImage.conjugate (h : IsOrthogonalImage ρ β) (h' : IsOrthogonalImage σ γ)
    (ht : HasRealTorus ρ k) (he : lClassOf β = lClassOf γ) :
    ∃ g : dual m, ∀ w, g.val * ρ w = σ w * g.val := by
  obtain ⟨e,he'⟩ := h.congr he
  obtain ⟨f,hf⟩ := h'
  apply ht.conjugate
  obtain ⟨a,ha⟩ := ht
  let b := a.val.val.trans (torusPairs m)
  apply IsWeightBasis.specialize (e := (f.trans e.symm).trans b)
  intro w x i
  have hw : e.symm (f ((σ w).val x)) = (ρ w).val (e.symm (f x)) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hf, he', LinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.trans_apply, hw]
  exact ha w _ i

end Langlands.Endoscopy.Real.ProductGlobalization
