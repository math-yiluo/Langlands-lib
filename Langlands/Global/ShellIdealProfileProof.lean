import Langlands.Global.ShellIdealProfile
import Langlands.Global.ValuationShellProof
import Langlands.Global.EulerIdealProfileProof

/-! # Products of valuation functions on disjoint blocks of primes -/

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Classical

namespace Langlands.Global.IdealCount

universe u

variable {ι : Type} [Fintype ι] {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]

omit [Fintype ι] in
private theorem power_order {E : Type u} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (t : Eˣ) (r : 𝓞 E)
    (hr : algebraMap (𝓞 E) E r = t.val) (n : ℕ) :
    r ∈ w.asIdeal ^ n ↔ n ≤ (-WithZero.log (w.valuation E t.val)).toNat := by
  have hn : w.valuation E t.val ≠ 0 := (Valuation.ne_zero_iff _).2 t.ne_zero
  have he : w.valuation E t.val = w.intValuation r := by
    rw [← hr, w.valuation_of_algebraMap]
  have hle : WithZero.log (w.valuation E t.val) ≤ 0 := by
    rw [WithZero.log_le_iff_le_exp hn, WithZero.exp_zero, he]
    exact w.intValuation_le_one _
  rw [← w.intValuation_le_pow_iff_mem, ← he, ← WithZero.log_le_iff_le_exp hn]
  omega

omit [Fintype ι] in
private theorem block_mem (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i))))
    (e : PrimeBlock p → ℕ) (t : ∀ i, (K i)ˣ)
    (ht : inBox (fun i => (⊤ : Ideal (𝓞 (K i)))) t) :
    inBox (fun i => ∏ w : p i, w.val.asIdeal ^ e ⟨i,w⟩) t ↔ e ≤ primeOrders p t := by
  unfold inBox
  rw [Pi.le_def, Sigma.forall]
  refine forall_congr' fun i => ?_
  obtain ⟨r, _, hr⟩ := (FractionalIdeal.mem_coeIdeal _).mp (ht i)
  have hp : (↑(Finset.univ : Finset ↥(p i)) : Set ↥(p i)).Pairwise
      (Function.onFun IsCoprime (fun w => w.val.asIdeal ^ e ⟨i,w⟩)) := by
    intro w _ w' _ h
    exact w.val.isCoprime_pow_of_ne w'.val (fun he => h (Subtype.ext he)) _ _
  simp only [FractionalIdeal.mem_coeIdeal, Ideal.prod_eq_iInf_of_pairwise_isCoprime hp]
  have hm : (∃ r' ∈ (⨅ w ∈ Finset.univ, (w : ↥(p i)).val.asIdeal ^ e ⟨i,w⟩),
      algebraMap (𝓞 (K i)) (K i) r' = (t i).val) ↔
      r ∈ (⨅ w ∈ Finset.univ, (w : ↥(p i)).val.asIdeal ^ e ⟨i,w⟩) := by
    constructor
    · rintro ⟨r', hr', he⟩
      rwa [← IsFractionRing.injective (𝓞 (K i)) (K i) (he.trans hr.symm)]
    · exact fun h => ⟨r, h, hr⟩
  rw [hm]
  simp only [Submodule.mem_iInf, Finset.mem_univ, forall_const]
  exact forall_congr' fun w => power_order w.val (t i) r hr _

private theorem block_mass (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i))))
    (e : PrimeBlock p → ℕ) :
    boxMass (fun i => ∏ w : p i, w.val.asIdeal ^ e ⟨i,w⟩) = powerMass (primeWeight p) e := by
  unfold boxMass powerMass primeWeight
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, inv_pow, Finset.prod_inv_distrib]

omit [Fintype ι] in
private theorem prime_weight_le (p : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i))))
    (w : PrimeBlock p) : primeWeight p w ≤ 1 / 2 := by
  have h : (2 : ℕ) ≤ Ideal.absNorm w.2.val.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm w.2.val
  rw [primeWeight, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

/-- Simultaneous expansion on rational tuples and in additive mass. -/
theorem shellIdealProfile : ShellIdealProfileStatement.{u} := by
  intro ι _ K _ _ V p H m hdis hcard hH hsum
  obtain ⟨B,hB⟩ := hcard
  choose A e d h using fun v =>
    (valuationShell (primeWeight (p v)) (fun w => by unfold primeWeight; positivity)
      (prime_weight_le (p v))).2 (H v) (m v) (hH v)
  let J (v : V) (a : A v) (i : ι) := ∏ w : p v i, w.val.asIdeal ^ e v a ⟨i,w⟩
  have hj (v : V) (a : A v) (i : ι) : J v a i ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.val.ne_bot
  have hc (v w : V) (hne : v ≠ w) (a : A v) (b : A w) (i : ι) :
      IsCoprime (J v a i) (J w b i) := by
    apply IsCoprime.prod_left
    intro s _
    apply IsCoprime.prod_right
    intro t _
    exact s.val.isCoprime_pow_of_ne t.val (fun he =>
      Finset.disjoint_left.mp (hdis v w hne i) s.property (he.symm ▸ t.property)) _ _
  have hm (v : V) : HasSum (fun a => d v a * boxMass (J v a)) (m v - 1) := by
    simp only [J, block_mass]
    exact (h v).1
  have ha : Summable (fun v => ∑' a, ‖d v a * boxMass (J v a)‖) := by
    refine (hsum.mul_left ((3 : ℝ) ^ B)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
    intro v
    simp only [J, block_mass]
    exact (h v).2.1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (hB v)) (tsum_nonneg fun _ => norm_nonneg _))
  obtain ⟨α,I,c,hM,ht⟩ := eulerIdealProfile K A J d hj hc (fun v => (hm v).summable) ha
  refine ⟨α,I,c,?_,fun t => ?_⟩
  · simpa only [fun v => (hm v).tsum_eq, add_sub_cancel] using hM
  rw [ht]
  split
  · next hi =>
      apply tprod_congr
      intro v
      simp only [J, block_mem _ _ _ hi, ((h v).2.2 (primeOrders (p v) t)).tsum_eq]
      ring
  · rfl

end Langlands.Global.IdealCount
