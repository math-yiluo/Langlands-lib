import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz

/-! # A nonzero common zero when there are fewer equations than variables -/

noncomputable section
namespace Langlands.FieldTheory
open MvPolynomial

variable (k : Type*) [Field k] {σ : Type*} [DecidableEq σ]

/-- The prime obtained by setting the coordinates in `s` to zero. -/
def coordinatePrime (s : Finset σ) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (aeval (fun i : σ => if i ∈ s then 0 else X i) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k)

instance (s : Finset σ) : (coordinatePrime k s).IsPrime := RingHom.ker_isPrime _

theorem coordinatePrime_insert {s : Finset σ} {i : σ} (hi : i ∉ s) :
    coordinatePrime k s < coordinatePrime k (insert i s) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro f hf
    let e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
      aeval (fun j : σ => if j ∈ insert i s then 0 else X j)
    have he : (fun j : σ => e (if j ∈ s then 0 else X j)) =
        fun j : σ => if j ∈ insert i s then 0 else X j := by
      funext j
      by_cases hj : j ∈ s <;> simp [hj, e]
    rw [coordinatePrime, RingHom.mem_ker] at hf ⊢
    have hh := congrArg e hf
    rw [comp_aeval_apply, he, map_zero] at hh
    exact hh
  · intro h
    have hX : X i ∈ coordinatePrime k (insert i s) := by
      rw [coordinatePrime, RingHom.mem_ker, aeval_X, ite_eq_left (Finset.mem_insert_self _ _)]
    have hx := h hX
    rw [coordinatePrime, RingHom.mem_ker, aeval_X, ite_eq_right hi] at hx
    exact X_ne_zero i hx

theorem card_le_height_coordinatePrime (s : Finset σ) :
    (s.card : ℕ∞) ≤ (coordinatePrime k s).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (coordinatePrime_insert k hi))

variable {k} in
/-- Over an algebraically closed field, fewer equations than variables cannot
cut out just the origin. -/
theorem exists_nonzero_common_zero [IsAlgClosed k] [Fintype σ] {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ k) (hp : ∀ i, aeval (0 : σ → k) (p i) = 0)
    (hc : Fintype.card ι < Fintype.card σ) :
    ∃ x : σ → k, x ≠ 0 ∧ ∀ i, aeval x (p i) = 0 := by
  classical
  let s := Finset.univ.image p
  let I := Ideal.span (s : Set (MvPolynomial σ k))
  have hz (x : σ → k) : x ∈ zeroLocus k I ↔ ∀ i, aeval x (p i) = 0 := by
    simp [I, zeroLocus_span, s]
  have hI : I ≠ ⊤ := by
    intro he
    have h0 := (hz 0).mpr hp
    simp [he, zeroLocus_top] at h0
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI
  have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := s) hP
  by_contra! hh
  have hsub : coordinatePrime k (Finset.univ : Finset σ) ≤ P := by
    refine le_trans ?_ (hP.1.1.radical_le_iff.mpr hP.1.2 : I.radical ≤ P)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have he : x = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := hh x hne
      exact hi ((hz x).mp hx i)
    rw [he]
    rw [coordinatePrime, RingHom.mem_ker] at hf
    simpa using hf
  have hcard : s.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq Finset.card_univ
  have hn := (card_le_height_coordinatePrime k (Finset.univ : Finset σ)).trans
    ((Ideal.height_mono hsub).trans hle)
  rw [Finset.card_univ, Nat.cast_le] at hn
  exact hc.not_ge (hn.trans hcard)

end Langlands.FieldTheory
