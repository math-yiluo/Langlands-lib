import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Connected spectra of polynomial and Laurent series rings

For a commutative ring `R`, the spectrum `Spec R` is connected if and only if `R` is nonzero and
its only idempotents are `0` and `1`. If `Spec R` is connected, then so are `Spec R[X]` and
`Spec R((X))`: every idempotent of `R((X))` is `0` or `1`, and `R[X]` is a subring of `R((X))`.
-/

namespace Langlands.RingTheory

open PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- The spectrum of a commutative ring is connected if and only if the ring is nonzero and its
only idempotents are `0` and `1`. -/
theorem connectedSpace_primeSpectrum_iff :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h
    refine ⟨PrimeSpectrum.nonempty_iff_nontrivial.1 h.toNonempty, fun e he => ?_⟩
    rcases _root_.isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩) with h0 | h1
    · left
      refine basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero ?_
      rw [basicOpen_zero]
      exact SetLike.coe_injective (by simpa using h0)
    · right
      refine basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one ?_
      rw [basicOpen_one]
      exact SetLike.coe_injective (by simpa using h1)
  · rintro ⟨hnt, hid⟩
    rw [connectedSpace_iff_clopen]
    refine ⟨PrimeSpectrum.nonempty_iff_nontrivial.2 hnt, fun s hs => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rcases hid e he with rfl | rfl
    · left
      simp
    · right
      simp

section HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- If all coefficients of a Hahn series lie in an ideal `I`, all coefficients of its
`(k + 1)`-st power lie in `I ^ (k + 1)`. -/
theorem HahnSeries.coeff_pow_succ_mem_pow (I : Ideal R) (x : HahnSeries Γ R)
    (hx : ∀ g, x.coeff g ∈ I) (k : ℕ) (g : Γ) : (x ^ (k + 1)).coeff g ∈ I ^ (k + 1) := by
  induction k generalizing g with
  | zero => simpa using hx g
  | succ k ih =>
    rw [pow_succ x (k + 1), HahnSeries.coeff_mul, pow_succ I (k + 1)]
    exact Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_mul (ih _) (hx _)

/-- An idempotent Hahn series whose coefficients vanish in all degrees `≤ 0` is zero. -/
theorem HahnSeries.eq_zero_of_isIdempotentElem_of_coeff_eq_zero {x : HahnSeries Γ R}
    (hx : IsIdempotentElem x) (h : ∀ g ≤ 0, x.coeff g = 0) : x = 0 := by
  by_contra hne
  have hle : x.orderTop + x.orderTop ≤ x.orderTop := by
    have := HahnSeries.orderTop_add_le_mul (x := x) (y := x)
    rwa [hx.eq] at this
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  have hpos : 0 < x.order := by
    by_contra hnp
    exact hne (HahnSeries.coeff_order_eq_zero.1 (h _ (not_lt.1 hnp)))
  exact absurd hle (not_le.2 (lt_add_of_pos_left _ hpos))

end HahnSeries

/-- The image of an idempotent under a ring map, applied coefficientwise to a Hahn series, is
idempotent. -/
theorem HahnSeries.isIdempotentElem_map {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {S : Type*} [CommRing S] (f : R →+* S) {x : HahnSeries Γ R}
    (hx : IsIdempotentElem x) : IsIdempotentElem (x.map f) := by
  have := HahnSeries.map_mul (Γ := Γ) f.toNonUnitalRingHom (x := x) (y := x)
  unfold IsIdempotentElem
  rw [hx.eq] at this
  exact this.symm

/-- An idempotent Laurent series all of whose coefficients are nilpotent is zero. -/
theorem LaurentSeries.eq_zero_of_isIdempotentElem_of_isNilpotent_coeff {e : LaurentSeries R}
    (he : IsIdempotentElem e) (hn : ∀ n, IsNilpotent (e.coeff n)) : e = 0 := by
  classical
  let J : Ideal R := Ideal.span ((Finset.Icc e.order 0).image e.coeff : Set R)
  have hJfg : J.FG := ⟨(Finset.Icc e.order 0).image e.coeff, rfl⟩
  have hJnil : J ≤ nilradical R := by
    rw [Ideal.span_le]
    intro r hr
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
    exact hn n
  obtain ⟨k, hk⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hJfg).2 hJnil
  have hJ (n : ℤ) (hn0 : n ≤ 0) : e.coeff n ∈ J := by
    by_cases hlt : n < e.order
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt]
      exact J.zero_mem
    · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
        ⟨n, Finset.mem_Icc.2 ⟨not_lt.1 hlt, hn0⟩, rfl⟩))
  have hbar : e.map (Ideal.Quotient.mk J) = 0 :=
    HahnSeries.eq_zero_of_isIdempotentElem_of_coeff_eq_zero
      (HahnSeries.isIdempotentElem_map _ he) fun n hn0 => by
        simpa [Ideal.Quotient.eq_zero_iff_mem] using hJ n hn0
  have hall (n : ℤ) : e.coeff n ∈ J := by
    have := congrArg (fun y : LaurentSeries (R ⧸ J) => y.coeff n) hbar
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  ext n
  have hmem := HahnSeries.coeff_pow_succ_mem_pow J e hall k n
  rw [he.pow_succ_eq, pow_succ, hk, zero_mul, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  simpa using hmem

/-- If `Spec R` is connected, the only idempotents of `R((X))` are `0` and `1`. -/
theorem LaurentSeries.isIdempotentElem_eq_zero_or_one [ConnectedSpace (PrimeSpectrum R)]
    {e : LaurentSeries R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  classical
  -- at every prime, the image of `e` is `0` or `1`
  have hP (P : PrimeSpectrum R) :
      (∀ n, e.coeff n ∈ P.asIdeal) ∨ (1 - e.coeff 0 ∈ P.asIdeal ∧
        ∀ n, n ≠ 0 → e.coeff n ∈ P.asIdeal) := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1
      (HahnSeries.isIdempotentElem_map (Ideal.Quotient.mk P.asIdeal) he) with h0 | h1
    · left
      intro n
      have := congrArg (fun y : LaurentSeries (R ⧸ P.asIdeal) => y.coeff n) h0
      simpa [Ideal.Quotient.eq_zero_iff_mem] using this
    · right
      refine ⟨?_, fun n hn => ?_⟩
      · have := congrArg (fun y : LaurentSeries (R ⧸ P.asIdeal) => y.coeff 0) h1
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_one, ite_true] at this
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, this, sub_self]
      · have := congrArg (fun y : LaurentSeries (R ⧸ P.asIdeal) => y.coeff n) h1
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_one, hn, ite_false] at this
        exact Ideal.Quotient.eq_zero_iff_mem.1 this
  -- the zero locus of the constant coefficient is clopen
  let s : Set (PrimeSpectrum R) := zeroLocus {e.coeff 0}
  have hcompl : sᶜ = zeroLocus {1 - e.coeff 0} := by
    ext P
    simp only [s, Set.mem_compl_iff, mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    constructor
    · intro h
      rcases hP P with h0 | ⟨h1, -⟩
      · exact absurd (h0 0) h
      · exact h1
    · intro h h'
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.asIdeal.add_mem h h'))
  have hclopen : IsClopen s :=
    ⟨isClosed_zeroLocus _, by rw [← isClosed_compl_iff, hcompl]; exact isClosed_zeroLocus _⟩
  rcases _root_.isClopen_iff.1 hclopen with hs | hs
  · -- `1 - e` has nilpotent coefficients
    right
    have hf : IsIdempotentElem (1 - e) := he.one_sub
    have hnil (n : ℤ) : IsNilpotent ((1 - e).coeff n) := by
      rw [nilpotent_iff_mem_prime]
      intro I hI
      let P : PrimeSpectrum R := ⟨I, hI⟩
      have hPs : P ∈ sᶜ := by rw [hs]; exact Set.notMem_empty P
      rw [hcompl] at hPs
      have h1 : 1 - e.coeff 0 ∈ I := by simpa [P] using hPs
      by_cases hn : n = 0
      · subst hn
        simpa [HahnSeries.coeff_one] using h1
      · rcases hP P with h0 | ⟨-, h0⟩
        · simpa [HahnSeries.coeff_one, hn, P] using h0 n
        · simpa [HahnSeries.coeff_one, hn, P] using h0 n hn
    exact (sub_eq_zero.1
      (LaurentSeries.eq_zero_of_isIdempotentElem_of_isNilpotent_coeff hf hnil)).symm
  · left
    refine LaurentSeries.eq_zero_of_isIdempotentElem_of_isNilpotent_coeff he fun n => ?_
    rw [nilpotent_iff_mem_prime]
    intro I hI
    let P : PrimeSpectrum R := ⟨I, hI⟩
    have hPs : P ∈ s := by rw [hs]; exact Set.mem_univ P
    have h0 : e.coeff 0 ∈ I := by simpa [s, P] using hPs
    by_cases hn : n = 0
    · subst hn
      exact h0
    · rcases hP P with h | ⟨-, h⟩
      · exact h n
      · exact h n hn

/-- If `Spec R` is connected, so is the spectrum of the Laurent series ring `R((X))`. -/
theorem LaurentSeries.connectedSpace_primeSpectrum [ConnectedSpace (PrimeSpectrum R)] :
    ConnectedSpace (PrimeSpectrum (LaurentSeries R)) := by
  have hnt : Nontrivial R := (connectedSpace_primeSpectrum_iff.1 inferInstance).1
  exact connectedSpace_primeSpectrum_iff.2
    ⟨inferInstance, fun e he => LaurentSeries.isIdempotentElem_eq_zero_or_one he⟩

/-- If `Spec R` is connected, so is the spectrum of the polynomial ring `R[X]`: its idempotents
are idempotents of `R((X))` through the injective map `R[X] → R[[X]] → R((X))`. -/
theorem Polynomial.connectedSpace_primeSpectrum [ConnectedSpace (PrimeSpectrum R)] :
    ConnectedSpace (PrimeSpectrum (Polynomial R)) := by
  have hnt : Nontrivial R := (connectedSpace_primeSpectrum_iff.1 inferInstance).1
  refine connectedSpace_primeSpectrum_iff.2 ⟨inferInstance, fun e he => ?_⟩
  let φ : Polynomial R →+* LaurentSeries R :=
    (HahnSeries.ofPowerSeries ℤ R).comp (Polynomial.coeToPowerSeries.ringHom (R := R))
  have hφ : Function.Injective φ :=
    (HahnSeries.ofPowerSeries_injective).comp (Polynomial.coe_injective R)
  rcases LaurentSeries.isIdempotentElem_eq_zero_or_one (he.map φ) with h | h
  · left
    exact hφ (by rw [h, map_zero])
  · right
    exact hφ (by rw [h, map_one])

end Langlands.RingTheory
