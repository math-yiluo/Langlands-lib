import Langlands.Endoscopy.Real.ProductRealOuterFactor

/-! # Resolving special orthogonal conjugacy by a single sign change -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle

open Parameter Weil.Archimedean CM
open EvenOrthogonal (dual dualAction)

universe u
variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ ψ : OrthogonalSection m χ}
  {f : EllipticLift m χ} (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)
  {e : Index s → ℤ} {x : RealSum} {k : s.I → ℕ} {D : RealData.{u} s}

/-- Invert the coordinate of half-sum zero. -/
def outerExponent (hn : s.NO = 2 * (m + 1)) (e : Index s → ℤ) (j : Index s) : ℤ :=
  if j = chamberOrder hn none then -e j else e j

theorem outerExponent_twice (e : Index s → ℤ) : outerExponent hn (outerExponent hn e) = e := by
  funext j
  by_cases hj : j = chamberOrder hn none <;> simp [outerExponent, hj]

theorem outerExponent_spectrum (e : Index s → ℤ) : SignedSpectrum x (outerExponent hn e) ↔
    SignedSpectrum x e := by
  have he : Int.natAbs ∘ outerExponent hn e = Int.natAbs ∘ e := by
    funext j
    simp only [Function.comp_apply, outerExponent]
    split <;> simp
  rw [SignedSpectrum, SignedSpectrum, he]

theorem elliptic_outer (e : Index s → ℤ) (w : RealWeil) :
    (ofWeights (outerExponent hn e)).elliptic (chamberOrder hn) w =
      ellipticOuter m ((ofWeights e).elliptic (chamberOrder hn) w) := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  let z := CircleCocycle.ratio w.complexPart
  change torusBase (outerExponent hn e) (axis (chamberOrder hn i) z) =
    ellipticReflection (fun j => torusBase e (axis (chamberOrder hn j) z)) i
  cases i <;> simp [ellipticReflection, torusBase_axis, outerExponent, chamberOrder_rho,
    torusRho, stableWeight, zpow_neg]
  exact Units.ext rfl

variable (c : TorusCocycle s)

theorem factors_iff_positive : c.Factors hn f φ ↔ ∃ g, φ.Intertwines (c.composed hn hf) g 1 := by
  let ψ := c.composed hn hf
  change (∃ g : dual m, ∀ w, SemidirectProduct.inl g * φ.val w =
    ψ.val w * SemidirectProduct.inl g) ↔ _
  apply exists_congr
  intro g
  change _ ↔ φ.Intertwines ψ g 1
  unfold OrthogonalSection.Intertwines
  apply forall_congr'
  intro w
  have hr : (ψ.val w).right = w := DFunLike.congr_fun ψ.property w
  have ht : (φ.val w).right = w := DFunLike.congr_fun φ.property w
  constructor
  · intro h
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, hr] using congrArg SemidirectProduct.left h
  · intro h
    apply SemidirectProduct.ext
    · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hr] using h
    · simp [ht,hr]

private theorem outer_commute (w : RealWeil) (g : dual m) :
    dualAction m (-1) (EvenOrthogonal.twist m χ w g) =
      EvenOrthogonal.twist m χ w (dualAction m (-1) g) := by
  change (dualAction m (-1) * dualAction m (χ w)) g = (dualAction m (χ w) * dualAction m (-1)) g
  rw [← map_mul, ← map_mul, mul_comm]

private theorem change_sign {a : ℤˣ} {g : dual m}
    (h : φ.Intertwines ((ofWeights e).composed hn hf) g a) :
    φ.Intertwines ((ofWeights (outerExponent hn e)).composed hn hf) (dualAction m (-1) g) (-a) := by
  intro w
  have hw := congrArg (dualAction m (-1)) (h w)
  have ha : dualAction m (-1) (dualAction m a (φ.val w).left) = dualAction m (-a) (φ.val w).left := by
    change (dualAction m (-1) * dualAction m a) _ = _
    rw [← map_mul, neg_one_mul]
  rw [map_mul, map_mul, ha, outer_commute] at hw
  have ho : (((ofWeights (outerExponent hn e)).composed hn hf).val w).left =
      dualAction m (-1) (((ofWeights e).composed hn hf).val w).left := by
    change (f ((ofWeights (outerExponent hn e)).elliptic (chamberOrder hn) w)).left = _
    rw [elliptic_outer, hf.outer]
    rfl
  rw [ho]
  exact hw

theorem reflected_iff_negative (e : Index s → ℤ) :
    (ofWeights (outerExponent hn e)).Factors hn f φ ↔
      ∃ g, φ.Intertwines ((ofWeights e).composed hn hf) g (-1) := by
  rw [factors_iff_positive hn hf]
  constructor
  · rintro ⟨g,hg⟩
    have h := change_sign hn hf hg
    rw [outerExponent_twice] at h
    exact ⟨_,h⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,by simpa only [neg_neg] using change_sign hn hf hg⟩

theorem outerFactors_iff_pair (e : Index s → ℤ) : (ofWeights e).OuterFactors hn hf φ ↔
    (ofWeights e).Factors hn f φ ∨ (ofWeights (outerExponent hn e)).Factors hn f φ := by
  rw [factors_iff_positive hn hf, reflected_iff_negative hn hf]
  constructor
  · rintro ⟨g,a,hg⟩
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact Or.inl ⟨g,hg⟩
    · exact Or.inr ⟨g,hg⟩
  · rintro (⟨g,hg⟩|⟨g,hg⟩) <;> exact ⟨g,_,hg⟩

private theorem both_signs (h : ∃ (g : dual m) (a : ℤˣ), φ.Intertwines ψ g a) :
    (∃ g, φ.Intertwines ψ g 1) ∧ (∃ g, φ.Intertwines ψ g (-1)) ↔ φ.Stable := by
  constructor
  · rintro ⟨⟨g,hg⟩,⟨b,hb⟩⟩
    refine ⟨g⁻¹ * b, fun w => ?_⟩
    have he := hg w
    rw [map_one, MulAut.one_apply] at he
    have hu : g⁻¹ * (ψ.val w).left = (φ.val w).left * (EvenOrthogonal.twist m χ w g)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
    rw [mul_assoc, hb, ← mul_assoc, hu, mul_assoc, map_mul, map_inv]
  · rintro ⟨t,ht⟩
    obtain ⟨g,a,hg⟩ := h
    rcases Int.units_eq_one_or a with rfl | rfl
    · refine ⟨⟨g,hg⟩,g * t,fun w => ?_⟩
      have he := hg w
      rw [map_one, MulAut.one_apply] at he
      rw [mul_assoc, ht, ← mul_assoc, he, mul_assoc, map_mul]
    · refine ⟨⟨g * t⁻¹,fun w => ?_⟩,g,hg⟩
      have he := ht w
      have hu : t⁻¹ * (φ.val w).left = dualAction m (-1) (φ.val w).left *
          (EvenOrthogonal.twist m χ w t)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
      rw [map_one, MulAut.one_apply, mul_assoc, hu, ← mul_assoc, hg, mul_assoc, map_mul, map_inv]

include hf in
theorem pair_iff (e : Index s → ℤ) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    (ofWeights e).Factors hn f φ ∨ (ofWeights (outerExponent hn e)).Factors hn f φ ↔
      SignedSpectrum x e := by
  rw [← outerFactors_iff_pair hn hf, outerFactors_weights_iff hn hf e h hx]

include hf in
theorem both_iff_stable (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (he : SignedSpectrum x e) :
    (ofWeights e).Factors hn f φ ∧ (ofWeights (outerExponent hn e)).Factors hn f φ ↔ φ.Stable := by
  rw [factors_iff_positive hn hf, reflected_iff_negative hn hf]
  exact both_signs ((outerFactors_weights_iff hn hf e h hx).mpr he)

include hf in
theorem factors_iff_of_stable (e : Index s → ℤ) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hs : φ.Stable) : (ofWeights e).Factors hn f φ ↔ SignedSpectrum x e :=
  ⟨fun he => (pair_iff hn hf e h hx).mp (.inl he),fun he => ((both_iff_stable hn hf h hx he).mpr hs).1⟩

theorem stable_of_zero (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (he : SignedSpectrum x e)
    (hz : e (chamberOrder hn none) = 0) : φ.Stable := by
  have hr : outerExponent hn e = e := by
    funext j
    by_cases hj : j = chamberOrder hn none <;> simp [outerExponent, hj, hz]
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ (h.sign_j hx)
  have hp := (pair_iff hn hf e h hx).mpr he
  apply (both_iff_stable hn hf h hx he).mp
  rw [hr, or_self] at hp
  exact ⟨hp,hr.symm ▸ hp⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle
