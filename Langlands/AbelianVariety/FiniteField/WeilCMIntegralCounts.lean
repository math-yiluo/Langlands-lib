import Langlands.AbelianVariety.FiniteField.WeilCMCountsProof
import Langlands.AbelianVariety.FiniteField.CMTypeCountsProof
import Langlands.AbelianVariety.FiniteField.HarrisPrimeCardProof
import Batteries.Tactic.OpenPrivate

/-! # CM types from integral local slope multiplicities -/

open NumberField NumberField.IsCMField IsDedekindDomain Langlands.Shimura WithZero

namespace Langlands.AbelianVariety

open private val_nat_prime inertia_conj val_conj from
  Langlands.AbelianVariety.FiniteField.WeilCMCountsProof

variable {L : Type} [Field L] [NumberField L]

/-- The order of an integral Weil number times the residue degree, divided by the
exponent of the field size. Only used at primes where the division is exact. -/
noncomputable def weilCMCount (a : ℕ) (X : 𝓞 L) (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (Ideal.span {X}) * w.asIdeal.inertiaDeg ℤ / a

variable [IsCMField L] {p a : ℕ} [hp : Fact p.Prime]

/-- Choose a CM type realizing integral local counts. Any element satisfying the
CM valuation formula then has the same normalized orders above `p` as `X`. -/
theorem exists_cmType_of_integral_counts (θ : ℂ →+* PadicAlgCl p) (ha : 0 < a)
    (X : 𝓞 L) (hxx : (X : L) * complexConj L X = (p : L) ^ a)
    (hd : ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      a ∣ multiplicity w.asIdeal (Ideal.span {X}) * w.asIdeal.inertiaDeg ℤ) :
    ∃ Φ : Langlands.Global.CMType L, ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = w} = weilCMCount a X w ∧
      ∀ (b : ℕ) (y : L),
        (w.valuation L y) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
          (w.valuation L ((p : L) ^ b)) ^ weilCMCount a X w →
        (w.valuation L X) ^ b = (w.valuation L y) ^ a := by
  have hX : X ≠ 0 := by
    intro h
    subst X
    exact (pow_ne_zero a (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : L) ≠ 0))
      (by simpa using hxx.symm)
  let m (w : HeightOneSpectrum (𝓞 L)) := multiplicity w.asIdeal (Ideal.span {X})
  have hm (w : HeightOneSpectrum (𝓞 L)) : w.valuation L X = exp (-(m w : ℤ)) :=
    (w.valuation_of_algebraMap (K := L) X).trans (w.intValuation_eq_exp_neg_multiplicity hX)
  have hn (w : HeightOneSpectrum (𝓞 L)) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
      a * weilCMCount a X w = m w * w.asIdeal.inertiaDeg ℤ := Nat.mul_div_cancel' (hd w hw)
  have hsum (w : HeightOneSpectrum (𝓞 L)) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
      weilCMCount a X w + weilCMCount a X (conjPrime w) =
        Nat.card {σ : L →+* ℂ // harrisPrime p θ σ = w} := by
    have hw' : (p : 𝓞 L) ∈ (conjPrime w).asIdeal := by
      simpa only [conjPrime_asIdeal, Ideal.mem_comap, RingHom.coe_coe, map_natCast] using hw
    have hmc : w.valuation L (complexConj L X) = exp (-(m (conjPrime w) : ℤ)) :=
      (w.valuation_of_algebraMap (K := L) (ringOfIntegersComplexConj L X)).trans
        ((val_conj w X hX).symm.trans ((conjPrime w).intValuation_eq_exp_neg_multiplicity hX))
    have he := congrArg (w.valuation L) hxx
    rw [map_mul, hm, hmc, map_pow, val_nat_prime w hw, ← exp_add, ← exp_nsmul, exp_inj,
      Int.nsmul_eq_mul, mul_neg, ← neg_add, neg_inj, ← Nat.cast_add, ← Nat.cast_mul,
      Nat.cast_inj] at he
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [mul_add, hn w hw, hn _ hw', inertia_conj, ← add_mul, he, mul_assoc,
      harrisPrimeCard L p θ w hw]
  obtain ⟨Φ, hΦ⟩ := cmTypeCounts L p θ (weilCMCount a X) hsum
  refine ⟨Φ, fun w hw => ⟨hΦ w hw, ?_⟩⟩
  intro b y hy
  have hpos := Nat.mul_pos (Ideal.ramificationIdx_pos ℤ w.asIdeal) (w.asIdeal.inertiaDeg_pos ℤ)
  apply (pow_left_inj₀ zero_le zero_le hpos.ne').mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm a, pow_mul _ (_ * _) a, hy, map_pow, hm,
    val_nat_prime w hw, ← pow_mul, ← pow_mul, ← exp_nsmul, ← exp_nsmul, exp_inj]
  simp only [Int.nsmul_eq_mul, mul_neg, neg_inj, ← Nat.cast_mul, Nat.cast_inj]
  calc
    _ = b * w.asIdeal.ramificationIdx ℤ * (a * weilCMCount a X w) := by rw [hn w hw]; ring
    _ = _ := by ring

end Langlands.AbelianVariety
