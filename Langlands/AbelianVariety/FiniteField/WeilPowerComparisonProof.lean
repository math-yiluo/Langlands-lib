import Langlands.AbelianVariety.FiniteField.WeilPowerComparisonStatement
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # A root of unity from matching valuations -/

open NumberField NumberField.IsCMField IsDedekindDomain IntermediateField

namespace Langlands.AbelianVariety

variable {L : Type} [Field L] [NumberField L] [IsCMField L] {σ : L →+* ℂ}
  {p a : ℕ} {x : L}

lemma IsWeilQNumber.mul_complexConj (hx : IsWeilQNumber (p ^ a) (σ x)) :
    x * complexConj L x = (p : L) ^ a := by
  have h : ‖σ x‖ = ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := hx.2.2 (ℚ⟮σ x⟯).val
  apply σ.injective
  rw [map_mul, complexEmbedding_complexConj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

omit [IsCMField L] [NumberField L] in
lemma IsWeilQNumber.integral_preimage {q : ℕ} (hx : IsWeilQNumber q (σ x)) :
    IsIntegral ℤ x :=
  (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp hx.1

private lemma unit_away (hx : IsWeilQNumber (p ^ a) (σ x))
    (w : HeightOneSpectrum (𝓞 L)) (hw : (p : 𝓞 L) ∉ w.asIdeal) :
    w.valuation L x = 1 := by
  have hp : w.valuation L (p : L) = 1 := by
    simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := L)).mpr hw
  have hxc : IsIntegral ℤ (complexConj L x) :=
    hx.integral_preimage.map (complexConj L).toRingEquiv.toRingHom.toIntAlgHom
  apply le_antisymm (w.valuation_le_one (K := L) ⟨x, hx.integral_preimage⟩)
  calc
    1 = w.valuation L x * w.valuation L (complexConj L x) := by
      rw [← map_mul, hx.mul_complexConj, map_pow, hp, one_pow]
    _ ≤ w.valuation L x := mul_le_of_le_one_right zero_le
      (w.valuation_le_one (K := L) ⟨_, hxc⟩)

theorem weilPowerComparison : WeilPowerComparisonStatement := by
  intro L _ _ _ σ p a b hp x y hx hy hv
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy.mul_complexConj ▸ pow_ne_zero b hp0 :
    y * complexConj L y ≠ 0)
  let z := x ^ b / y ^ a
  have hi : IsIntegral ℤ z := by
    suffices z ∈ (algebraMap (𝓞 L) L).range by
      obtain ⟨r, hr⟩ := this
      exact hr ▸ (show IsIntegral ℤ (algebraMap (𝓞 L) L r) from r.isIntegral_coe)
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    have he : w.valuation L x ^ b = w.valuation L y ^ a := by
      by_cases hw : (p : 𝓞 L) ∈ w.asIdeal
      · exact hv w hw
      rw [unit_away hx w hw, unit_away hy w hw, one_pow, one_pow]
    dsimp [z]
    rw [map_div₀, map_pow, map_pow, he, div_self (pow_ne_zero a
      ((Valuation.ne_zero_iff _).mpr hy0))]
  have hz : z * complexConj L z = 1 := by
    dsimp [z]
    rw [map_div₀, map_pow, map_pow, div_mul_div_comm, ← mul_pow, ← mul_pow,
      hx.mul_complexConj, hy.mul_complexConj, ← pow_mul, ← pow_mul, Nat.mul_comm a b,
      div_self (pow_ne_zero _ hp0)]
  have hn (φ : L →+* ℂ) : ‖φ z‖ = 1 := by
    have h := congrArg φ hz
    rw [map_mul, complexEmbedding_complexConj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      map_one, Complex.ofReal_eq_one] at h
    nlinarith [norm_nonneg (φ z)]
  obtain ⟨d, hd, he⟩ := Embeddings.pow_eq_one_of_norm_eq_one L ℂ hi hn
  refine ⟨d, hd, ?_⟩
  dsimp [z] at he
  rwa [div_pow, ← pow_mul, ← pow_mul, div_eq_one_iff_eq (pow_ne_zero _ hy0)] at he

end Langlands.AbelianVariety
