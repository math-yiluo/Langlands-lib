import Langlands.Stabilization.Descent.TamagawaIndex
import Langlands.Stabilization.Descent.TamagawaDualityProof
import Langlands.Stabilization.Descent.TamagawaComponentsProof
import Langlands.Stabilization.Descent.TamagawaLatticeProof
import Langlands.Stabilization.Descent.TamagawaRestrictionProof
import Mathlib.Tactic.Ring

/-! # Combining the component count and the two character indices -/

noncomputable section

namespace Langlands.Stabilization.Descent

open TwistedElliptic Langlands.Endoscopy.LocalDuality Tamagawa

private theorem index_additive {X Y : Type*} [CommGroup X] [CommGroup Y] (f : X →* Y) :
    (MonoidHom.toAdditive f).range.index = f.range.index := by
  have he : (MonoidHom.toAdditive f).range = Subgroup.toAddSubgroup f.range := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.toMul,rfl⟩
    · rintro ⟨a,ha⟩
      exact ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩
  rw [he, Subgroup.index_toAddSubgroup]

private theorem combine_indices {d i j n k : ℕ} {δ τ v w x : ℝ}
    (hn : d * i = n) (hj : (δ / k) * i = j) (hv : x * w = j * v)
    (hx : x ≠ 0) (hw : w ≠ 0) (ht : τ ≠ 0) :
    (d : ℝ) = x⁻¹ * τ * (descentConstant δ τ v n k)⁻¹ * w⁻¹ := by
  calc
    (d : ℝ) = d * (x * w) * (x * w)⁻¹ * (τ * τ⁻¹) := by
      rw [mul_inv_cancel₀ ht, mul_one, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hx hw), mul_one]
    _ = d * (δ / k * i * v) * (x * w)⁻¹ * (τ * τ⁻¹) := by
      rw [hj, ← hv]
    _ = _ := by
      rw [← hn, descentConstant, Nat.cast_mul]
      simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
      ring

/-- The cohomological degree-one index in the normalization of VII.5.8. -/
theorem tamagawaIndex : TamagawaIndexStatement := by
  intro F _ _ I G _ _ i R a b hv hd hb hadj ht hinj U V _ _ _ _ L M _ ρ _ p hs hp hc ho hk
  obtain ⟨e,_⟩ := tamagawaComponents (Gal F) _ U V L M ρ p hs hp hc ho hk
  let : Finite (coverCharacters R).H0 := Finite.of_equiv _ e.symm.toEquiv
  have he := (tamagawaDuality R a b hv hd hb hadj).2
  obtain ⟨_,_,_,hres⟩ := tamagawaRestriction (Gal F) _ _ (dualRestriction R) ht hinj
    (Function.bijective_id)
  have hn : R.d * (fullRestriction R).range.index = Nat.card (Components ρ) := by
    rw [he, fullRestriction, index_additive, hres]
    exact Nat.card_congr e.toEquiv
  refine ⟨hn, ?_⟩
  intro θ _ Z _ _ _ _ k hrel B _ r _ _ ι _ u v E _ _ _ _ _ μ _ LG LH _ _ _ _ j l φ hi hdual
    τ hτ x C
  have hvol := (tamagawaLattice _ _ _ (thetaRestriction R θ) r ι u v E μ LG LH j l hi hdual).2
  have hle : (thetaRestriction R θ).range ≤ (fullRestriction R).range := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  have hind : splitDet θ / k * (fullRestriction R).range.index =
      ((thetaRestriction R θ).range.index : ℝ) := by
    rw [← hrel, ← Nat.cast_mul, AddSubgroup.relIndex_mul_index hle]
  have hx : x ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast (Nat.card_pos (α := r.ker)).ne'
    · exact_mod_cast r.range.index_ne_zero_of_finite
  exact ⟨hvol, combine_indices hn hind hvol hx (ZLattice.covolume_pos LH μ).ne' hτ⟩

end Langlands.Stabilization.Descent
