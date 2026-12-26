import Langlands.Endoscopy.Weighted.DedekindExpansion
import Mathlib.FieldTheory.Finite.Basic

/-! # Uniqueness and change of coefficients of expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DedekindExpansion
open PowerSeries

universe u v w
variable {A : Type u} [CommRing A] {Q : Ideal A} {t : A} {L : Type v} [Field L]

/-- Transport the expansion to any field containing the residue field. -/
def baseChange (s : DedekindExpansion Q t) (j : (A ⧸ Q) →+* L) : A →+* PowerSeries L :=
  (PowerSeries.map j).comp s.series

variable (s : DedekindExpansion Q t) (j : (A ⧸ Q) →+* L)

theorem baseChange_parameter : s.baseChange j t = X :=
  (congrArg (PowerSeries.map j) s.parameter).trans (PowerSeries.map_X j)

theorem baseChange_reduction (a : A) :
    constantCoeff (s.baseChange j a) = j (Ideal.Quotient.mk Q a) :=
  congrArg j (s.reduction a)

include s in
theorem mem : t ∈ Q := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← s.reduction, s.parameter, constantCoeff_X]

include s in
theorem notMem_sq [Q.IsMaximal] : t ∉ Q ^ 2 := by
  intro ht
  have hx (a : A) (ha : a ∈ Q) : X ∣ s.series a :=
    X_dvd_iff.mpr ((s.reduction a).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  have hs (a : A) (ha : a ∈ Q ^ 2) : X ^ 2 ∣ s.series a := by
    rw [sq] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      rw [map_mul, sq]
      exact mul_dvd_mul (hx b hb) (hx c hc)
    · intro b c hb hc
      rw [map_add]
      exact dvd_add hb hc
  have h := X_pow_dvd_iff.mp (hs _ ht) 1 (by decide)
  rw [s.parameter, coeff_one_X] at h
  exact one_ne_zero h

private theorem pow_gain {k : Type w} [Field k] [Fintype k] (i : k →+* L)
    {a b : PowerSeries L} {n : ℕ} (h : X ^ (n + 1) ∣ a - b) :
    X ^ (n + 2) ∣ a ^ Fintype.card k - b ^ Fintype.card k := by
  obtain ⟨p, hp, d, hp', hd⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨hp'⟩
  have : CharP L p := (i.charP_iff i.injective p).mp hp
  have : CharP (PowerSeries L) p := (C.charP_iff C_injective p).mp this
  have he : a ^ Fintype.card k - b ^ Fintype.card k = (a - b) ^ Fintype.card k := by
    rw [hd, sub_pow_char_pow]
  rw [he]
  have hc : 1 < Fintype.card k := Fintype.one_lt_card
  have hv := pow_dvd_pow_of_dvd h (Fintype.card k)
  rw [← pow_mul] at hv
  exact (pow_dvd_pow _ (by nlinarith : n + 2 ≤ (n + 1) * Fintype.card k)).trans hv

private theorem eq_of_dvd {a b : PowerSeries L} (h : ∀ n : ℕ, X ^ (n + 1) ∣ a - b) : a = b := by
  ext n
  have he := X_pow_dvd_iff.mp (h n) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at he

/-- A finite subfield maps to constant series. -/
theorem constant {k : Type w} [Field k] [Finite k] (i : k →+* A) (x : k) :
    s.baseChange j (i x) = C (j (Ideal.Quotient.mk Q (i x))) := by
  let := Fintype.ofFinite k
  let r := (j.comp (Ideal.Quotient.mk Q)).comp i
  let f := (s.baseChange j).comp i
  let g := C.comp r
  change f x = g x
  apply eq_of_dvd
  intro n
  induction n with
  | zero =>
    rw [zero_add, pow_one, X_dvd_iff, map_sub, sub_eq_zero]
    exact (s.baseChange_reduction j (i x)).trans (constantCoeff_C _).symm
  | succ n ih =>
    have h := pow_gain r ih
    rwa [← map_pow, ← map_pow, FiniteField.pow_card] at h

variable [Q.IsMaximal] [IsDedekindDomain A] [Finite (A ⧸ Q)]

/-- The parameter and the specified residue embedding determine the entire map. -/
theorem unique (f : A →+* PowerSeries L) (ht : f t = X)
    (hr : ∀ a, constantCoeff (f a) = j (Ideal.Quotient.mk Q a)) : f = s.baseChange j := by
  let := Ideal.Quotient.field Q
  let := Fintype.ofFinite (A ⧸ Q)
  let g := s.baseChange j
  have h₀ (x : A) : X ∣ f x - g x := by
    rw [X_dvd_iff, map_sub, sub_eq_zero, hr]
    exact (s.baseChange_reduction j x).symm
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr
    (show Ideal.span {t} ≤ Q from (Ideal.span_singleton_le_iff_mem _).mpr s.mem)
  have hn : ¬ J ≤ Q := by
    intro hj
    apply s.notMem_sq
    rw [sq, ← Ideal.span_singleton_le_iff_mem, hJ]
    exact mul_le_mul_right hj _
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hn
  have hu : IsUnit (f b) := isUnit_iff_constantCoeff.mpr (by
    rw [hr, isUnit_iff_ne_zero, map_ne_zero_iff j j.injective]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hb')
  have hv (n : ℕ) (x : A) : X ^ (n + 1) ∣ f x - g x := by
    induction n generalizing x with
    | zero => simpa using h₀ x
    | succ n ih =>
      let q := Fintype.card (A ⧸ Q)
      let y := x - x ^ q
      have hy : y ∈ Q := by
        unfold y q
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
      have hyb : y * b ∈ Ideal.span {t} := hJ.symm ▸ Ideal.mul_mem_mul hy hb
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hyb
      have hxg : X ∣ g y := X_dvd_iff.mpr ((s.baseChange_reduction j y).trans
        ((congrArg j (Ideal.Quotient.eq_zero_iff_mem.mpr hy)).trans (map_zero j)))
      have he : (f y - g y) * f b = X * (f a - g a) - g y * (f b - g b) := by
        have hf := congrArg f ha
        have hg := congrArg g ha
        rw [map_mul, map_mul, ht] at hf
        rw [map_mul, map_mul, show g t = X from s.baseChange_parameter j] at hg
        rw [sub_mul, hf, mul_sub, mul_sub, hg]
        ring
      have hy' : X ^ (n + 2) ∣ f y - g y := by
        apply hu.dvd_mul_right.mp
        rw [he, pow_succ' _ (n+1)]
        exact dvd_sub (mul_dvd_mul (dvd_refl _) (ih a)) (mul_dvd_mul hxg (ih b))
      have hq := pow_gain (k := A ⧸ Q) j (ih x)
      have hh := dvd_add hy' hq
      dsimp only [y, q] at hh
      rw [map_sub, map_sub, map_pow, map_pow, sub_sub_sub_comm, sub_add_cancel] at hh
      exact hh
  exact RingHom.ext fun x => eq_of_dvd (fun n => hv n x)

/-- If an endomorphism fixes the parameter, its action in the expansion is
coefficientwise as soon as the corresponding residue actions agree. -/
theorem equivariant (σ : A →+* A) (φ : L →+* L) (ht : σ t = t)
    (hr : ∀ a, j (Ideal.Quotient.mk Q (σ a)) = φ (j (Ideal.Quotient.mk Q a))) (a : A) :
    s.baseChange j (σ a) = PowerSeries.map φ (s.baseChange j a) := by
  have h₁ := s.unique (φ.comp j) ((s.baseChange j).comp σ)
    (by rw [RingHom.comp_apply, ht, baseChange_parameter])
    (fun x => (s.baseChange_reduction j (σ x)).trans (hr x))
  have h₂ := s.unique (φ.comp j) ((PowerSeries.map φ).comp (s.baseChange j))
    (by rw [RingHom.comp_apply, baseChange_parameter, map_X])
    (fun x => congrArg φ (s.baseChange_reduction j x))
  exact DFunLike.congr_fun (h₁.trans h₂.symm) a

end Langlands.Endoscopy.Weighted.DedekindExpansion
