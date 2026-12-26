import Langlands.Stabilization.Descent.TamagawaRatio
import Langlands.Stabilization.Descent.TamagawaVolumeProof
import Langlands.Stabilization.Descent.TamagawaComparisonProof
import Langlands.Stabilization.Descent.TamagawaIndexProof

/-! # Computation and transport of the global ratio -/

namespace Langlands.Stabilization.Descent

private lemma ratio_cancel (a b d τ τI τH x h j z C v : ℝ)
    (hτ : τ ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (h₁ : a / b = τI / τ * d * z)
    (h₂ : τI = τH * x * h⁻¹ * j * z⁻¹)
    (h₃ : d = x⁻¹ * τ * C⁻¹ * v⁻¹) :
    a / b = C⁻¹ * τH * h⁻¹ * j * v⁻¹ := by
  rw [h₁, h₂, h₃, div_eq_mul_inv]
  calc
    _ = C⁻¹ * τH * h⁻¹ * j * v⁻¹ * (τ * τ⁻¹) * (x * x⁻¹) * (z * z⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hτ, mul_inv_cancel₀ hx, mul_inv_cancel₀ hz, mul_one,
      mul_one, mul_one]

/-- The ratio for every rational representative in VII.7.10. -/
theorem tamagawaRatio : TamagawaRatioStatement := by
  intro F _ _ I G _ _ i R a b hv hd hb hadj ht hinj U V _ _ _ _ L M _ ρ _ p hs hp hc ho hk
    θ _ Z _ _ _ _ k hrel B _ r _ _ ι _ ba bb E _ _ _ _ _ μ _ LG LH _ _ _ _ j l φ hi he τ hτ x C
  have h₃ := ((tamagawaIndex R a b hv hd hb hadj ht hinj U V L M ρ p hs hp hc ho hk).2
    θ Z hrel B r ι ba bb E μ LG LH j l hi he τ hτ).2
  intro A₀ A T _ _ _ _ _ _ f g K m ν _ _ Ω W _ _ _ _ π S _ Q _ _ P _ τI hex hπ hfin hm
    hP hint hloc Y htotal
  have h₁ := (tamagawaVolume A₀ A T f g K m ν Ω W π S Q P R.d τI τ hex hπ hfin hm hP hint
    hloc hτ htotal).2.2
  intro I₀ _ H L₀ _ _ J Z₀ _ _ _ c X _ μ₀ _ _ _ _ t q κ vH τH hgen ht₀ hq hlift hvH hH hI
  have h₂ := (tamagawaComparison I₀ H L₀ J (∀ v, Q v) Z₀ c _ B r X μ₀ t q κ vH τH τI
    hgen ht₀ hq hlift hvH hH hI).2
  have hx : x ≠ 0 := div_ne_zero (by exact_mod_cast (Nat.card_pos (α := r.ker)).ne')
    (by exact_mod_cast r.range.index_ne_zero_of_finite)
  have hz : (Nat.card (∀ v, Q v) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ∀ v, Q v)).ne'
  rw [← Nat.cast_prod, ← Nat.card_pi] at h₁
  intro D _ orbit I' J' _ _ H' K' e eV L' _ _ eL τ' hrat hlocal hL hτ' d
  have hlat : L' d = LH := by
    apply le_antisymm
    · intro y hy
      obtain ⟨z, hz'⟩ := (eL d).surjective ⟨y,hy⟩
      have hy' := hL d z
      rw [hz'] at hy'
      exact (show y = (z : E) from hy').symm ▸ z.property
    · intro y hy
      have hy' : (eL d ⟨y,hy⟩ : E) = y := hL d ⟨y,hy⟩
      exact hy' ▸ (eL d ⟨y,hy⟩).property
  rw [← Nat.card_congr orbit, hτ' d, ← hrat d, ← hlocal d, Subgroup.index_map_equiv,
    Subgroup.index_map_equiv, hlat]
  exact ratio_cancel _ _ _ _ _ _ _ _ _ _ _ _ hτ hx hz h₁ h₂ h₃

end Langlands.Stabilization.Descent
