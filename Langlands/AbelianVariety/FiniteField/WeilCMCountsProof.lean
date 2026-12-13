import Langlands.AbelianVariety.FiniteField.WeilCMCountsStatement

/-! # Computing integral CM multiplicities -/

open NumberField NumberField.IsCMField IsDedekindDomain Langlands.Shimura WithZero
open scoped Pointwise

namespace Langlands.AbelianVariety

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

omit [IsCMField L] in
private lemma val_nat_prime {p : ℕ} [hp : Fact p.Prime] (w : HeightOneSpectrum (𝓞 L))
    (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.valuation L (p : L) = exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) := by
  let P := Ideal.span {(p : ℤ)}
  have : w.asIdeal.LiesOver P := (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top'
    (Nat.prime_iff_prime_int.mp hp.out)).mpr (by simpa using hw)
  have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : P.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    simp [P, Ideal.map_span]
  have hr := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P w.asIdeal
    (by rw [he]; exact (Ideal.span_singleton_eq_bot.not.mpr hp0))
  rw [he] at hr
  rw [hr, ← w.intValuation_eq_exp_neg_multiplicity hp0, ← w.valuation_of_algebraMap (K := L)]
  exact congrArg (w.valuation L) (map_natCast (algebraMap (𝓞 L) L) p).symm

private lemma inertia_conj (w : HeightOneSpectrum (𝓞 L)) :
    (conjPrime w).asIdeal.inertiaDeg ℤ = w.asIdeal.inertiaDeg ℤ := by
  let g := ringOfIntegersComplexConj L
  have h : (conjPrime w).asIdeal = g⁻¹ • w.asIdeal := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    rfl
  rw [h, Ideal.inertiaDeg_smul]

private lemma val_conj (w : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L) (hx : x ≠ 0) :
    (conjPrime w).intValuation x = w.intValuation (ringOfIntegersComplexConj L x) := by
  let g := (ringOfIntegersComplexConj L).toRingEquiv
  have he (n : ℕ) : x ∈ (conjPrime w).asIdeal ^ n ↔ g x ∈ w.asIdeal ^ n := by
    change x ∈ (w.asIdeal.comap g.symm.symm) ^ n ↔ x ∈ (w.asIdeal ^ n).comap g.symm.symm
    rw [← Ideal.map_comap_of_equiv g.symm, ← Ideal.map_comap_of_equiv g.symm, Ideal.map_pow]
  have h (n : ℕ) : (conjPrime w).intValuation x ≤ exp (-(n : ℤ)) ↔
      w.intValuation (g x) ≤ exp (-(n : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact he n
  change (conjPrime w).intValuation x = w.intValuation (g x)
  apply le_antisymm
  · rw [w.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff g g.injective).mpr hx), h, ← w.intValuation_eq_exp_neg_multiplicity
        ((map_ne_zero_iff g g.injective).mpr hx)]
  · rw [(conjPrime w).intValuation_eq_exp_neg_multiplicity hx, ← h,
      ← (conjPrime w).intValuation_eq_exp_neg_multiplicity hx]

theorem weilCMCounts : WeilCMCountsStatement := by
  intro L _ _ _ p a hp _ha x hx hxx hd
  let X : 𝓞 L := ⟨x, hx⟩
  have hX : X ≠ 0 := by
    have hx0 : x ≠ 0 := left_ne_zero_of_mul (hxx ▸ pow_ne_zero a
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) : x * complexConj L x ≠ 0)
    exact fun h => hx0 (congrArg (algebraMap (𝓞 L) L) h |>.trans (map_zero _))
  let m (w : HeightOneSpectrum (𝓞 L)) := multiplicity w.asIdeal (Ideal.span {X})
  have hm (w : HeightOneSpectrum (𝓞 L)) : w.valuation L x = exp (-(m w : ℤ)) :=
    (w.valuation_of_algebraMap (K := L) X).trans (w.intValuation_eq_exp_neg_multiplicity hX)
  refine ⟨fun w => m w * (w.asIdeal.inertiaDeg ℤ / a), ?_⟩
  intro w hw
  have hdw := Nat.mul_div_cancel' (hd w hw)
  have hpm := val_nat_prime w hw
  constructor
  · have hmc : w.valuation L (complexConj L x) = exp (-(m (conjPrime w) : ℤ)) :=
      (w.valuation_of_algebraMap (K := L) (ringOfIntegersComplexConj L X)).trans
        ((val_conj w X hX).symm.trans ((conjPrime w).intValuation_eq_exp_neg_multiplicity hX))
    have he := congrArg (w.valuation L) hxx
    rw [map_mul, hm, hmc, map_pow, hpm, ← exp_add, ← exp_nsmul, exp_inj,
      Int.nsmul_eq_mul, mul_neg, ← neg_add, neg_inj, ← Nat.cast_add, ← Nat.cast_mul,
      Nat.cast_inj] at he
    dsimp only
    rw [inertia_conj, ← add_mul, he, mul_comm a, mul_assoc, hdw]
  · intro b y hy
    have hpos := Nat.mul_pos (Ideal.ramificationIdx_pos ℤ w.asIdeal) (w.asIdeal.inertiaDeg_pos ℤ)
    apply (pow_left_inj₀ zero_le zero_le hpos.ne').mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm a, pow_mul _ (_ * _) a, hy, map_pow, hm, hpm]
    rw [← pow_mul, ← pow_mul, ← exp_nsmul, ← exp_nsmul, exp_inj]
    simp only [Int.nsmul_eq_mul, mul_neg, neg_inj, ← Nat.cast_mul, Nat.cast_inj]
    calc
      _ = b * (w.asIdeal.ramificationIdx ℤ * (a * (w.asIdeal.inertiaDeg ℤ / a))) * m w := by
        rw [hdw]
      _ = _ := by ring

end Langlands.AbelianVariety
