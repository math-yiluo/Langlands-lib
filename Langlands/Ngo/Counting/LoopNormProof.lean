import Langlands.Ngo.Counting.LoopNorm
import Mathlib.Tactic.Group

namespace Langlands.Ngo.Counting

open GroupTheory Function

universe u v

variable {T : Type u} [CommGroup T] {P : Type v} [CommGroup P]

lemma frobeniusNorm_map (σ : T ≃* T) (s : P ≃* P) (φ : T →* P)
    (h : ∀ a, φ (σ a) = s (φ a)) (a : T) (n : ℕ) :
    φ (frobeniusNorm σ a n) = frobeniusNorm s (φ a) n := by
  induction n with
  | zero => simp [frobeniusNorm]
  | succ n ih => rw [frobeniusNorm, map_mul, h, ih, frobeniusNorm]

lemma frobeniusNorm_add (σ : T ≃* T) (a : T) (m n : ℕ) :
    frobeniusNorm σ a (m+n) = frobeniusNorm σ a m * σ^[m] (frobeniusNorm σ a n) := by
  induction m with
  | zero => simp [frobeniusNorm]
  | succ m ih =>
    rw [Nat.succ_add, frobeniusNorm, ih, map_mul, frobeniusNorm,
      iterate_succ_apply', mul_assoc]

lemma periodic_of_frobeniusNorm (σ : T ≃* T) (a : T) (n : ℕ)
    (h : frobeniusNorm σ a n = 1) : IsPeriodicPt σ n a := by
  have e := frobeniusNorm_add σ a n 1
  rw [frobeniusNorm, h, map_one, mul_one, one_mul] at e
  change σ^[n] a = a
  simpa [frobeniusNorm] using e.symm

private lemma norm_shift (σ : T ≃* T) (a : T) (m n : ℕ) :
    σ^[m] (frobeniusNorm σ a n) = frobeniusNorm σ (σ^[m] a) n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact frobeniusNorm_map σ σ σ.toMonoidHom (fun _ => rfl) _ n

private lemma norm_repeat (σ : T ≃* T) (a : T) (r m : ℕ) (h : IsPeriodicPt σ r a) :
    frobeniusNorm σ a (r*m) = (frobeniusNorm σ a r)^m := by
  induction m with
  | zero => simp [frobeniusNorm]
  | succ m ih =>
    rw [Nat.mul_succ, frobeniusNorm_add, ih, norm_shift, (h.mul_const m).eq, pow_succ]

private lemma norm_change (σ : T ≃* T) (d : T) (n : ℕ) :
    frobeniusNorm σ (d * (σ d)⁻¹) n = d * (σ^[n] d)⁻¹ := by
  induction n with
  | zero => simp [frobeniusNorm]
  | succ n ih => rw [frobeniusNorm, ih, map_mul, map_inv, iterate_succ_apply']; group

private lemma norm_mul (σ : T ≃* T) (a b : T) (n : ℕ) :
    frobeniusNorm σ (a * b) n = frobeniusNorm σ a n * frobeniusNorm σ b n := by
  induction n with
  | zero => simp [frobeniusNorm]
  | succ n ih => simp only [frobeniusNorm, ih, map_mul]; ac_rfl

lemma twistClass_eq_one_iff (s : P ≃* P) (p : P) :
    twistClass s p = 1 ↔ ∃ d, d * (s d)⁻¹ = p :=
  QuotientGroup.eq_one_iff (N := (twistChange s).range) p

lemma twistClass_apply (s : P ≃* P) (p : P) :
    twistClass s (s p) = twistClass s p := by
  have e := (twistClass_eq_one_iff s _).2 ⟨p, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  exact e.symm

private lemma norm_one_of_torsion (s : P ≃* P) (hp : ∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p)
    (p : P) (ht : IsOfFinOrder (twistClass s p)) : ∃ n : ℕ, 0 < n ∧ frobeniusNorm s p n = 1 := by
  obtain ⟨m, hm, he⟩ := ht.exists_pow_eq_one
  rw [← map_pow, twistClass_eq_one_iff] at he
  obtain ⟨q, hq⟩ := he
  obtain ⟨i, hi, hpi⟩ := hp p
  obtain ⟨j, hj, hqj⟩ := hp q
  refine ⟨i*j*m, Nat.mul_pos (Nat.mul_pos hi hj) hm, ?_⟩
  have hpow : frobeniusNorm s p (i*j) ^ m = frobeniusNorm s (p^m) (i*j) :=
    frobeniusNorm_map s s (powMonoidHom m) (fun a => (map_pow s a m).symm) p (i*j)
  rw [norm_repeat s p _ _ (hpi.mul_const j), hpow, ← hq, norm_change, (hqj.const_mul i).eq,
    mul_inv_cancel]

private lemma torsion_of_norm_one (s : P ≃* P) (p : P) (n : ℕ) (hn : 0 < n)
    (h : frobeniusNorm s p n = 1) : IsOfFinOrder (twistClass s p) := by
  have hpow (i : ℕ) : twistClass s (frobeniusNorm s p i) = (twistClass s p)^i := by
    induction i with
    | zero => simp [frobeniusNorm]
    | succ i ih => rw [frobeniusNorm, map_mul, twistClass_apply, ih, pow_succ']
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← hpow, h, map_one]⟩

/-- Lift a torsion twist by correcting the finite norm in the kernel. -/
theorem loopNorm : LoopNormStatement.{u,v} := by
  intro T _ P _ σ s φ hsur he hp hl
  constructor
  · intro p
    constructor
    · intro ht
      obtain ⟨n, hn, hnorm⟩ := norm_one_of_torsion s hp p ht
      obtain ⟨a, rfl⟩ := hsur p
      obtain ⟨d, hd, hd'⟩ := hl n hn (frobeniusNorm σ a n) (by
        rw [MonoidHom.mem_ker, frobeniusNorm_map σ s φ he, hnorm])
      rw [MonoidHom.mem_ker] at hd
      let b := a * (d * (σ d)⁻¹)⁻¹
      have hb : frobeniusNorm σ b n = 1 := by
        have hinv (t : T) : frobeniusNorm σ t⁻¹ n = (frobeniusNorm σ t n)⁻¹ := by
          exact (frobeniusNorm_map σ σ (invMonoidHom : T →* T)
            (fun x => (map_inv σ x).symm) t n).symm
        unfold b
        rw [norm_mul, hinv, norm_change, mul_inv_eq_one]
        exact eq_mul_inv_iff_mul_eq.mpr hd'
      refine ⟨b, n, ?_, hn, hb, periodic_of_frobeniusNorm σ b n hb⟩
      simp [b, he, hd]
    · rintro ⟨a, n, rfl, hn, h, -⟩
      apply torsion_of_norm_one s _ n hn
      rw [← frobeniusNorm_map σ s φ he, h, map_one]
  · intro a n hn
    rw [twistClass_eq_one_iff]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨b, rfl⟩ := hsur q
      obtain ⟨c, -, hc⟩ := hl 1 Nat.one_pos (a * (b * (σ b)⁻¹)⁻¹) (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, he, hq, mul_inv_cancel])
      rw [iterate_one, ← eq_mul_inv_iff_mul_eq] at hc
      have ha : a = (b*c) * (σ (b*c))⁻¹ := by
        rw [map_mul, mul_inv]
        calc
          a = (b * (σ b)⁻¹) * (c * (σ c)⁻¹) := by rw [← hc, ← mul_assoc, mul_comm _ a, mul_assoc, mul_inv_cancel, mul_one]
          _ = _ := by ac_rfl
      refine ⟨b*c, ha, ?_⟩
      rw [ha, norm_change, mul_inv_eq_one] at hn
      exact hn.symm
    · rintro ⟨d, rfl, -⟩
      exact ⟨φ d, by rw [map_mul, map_inv, he]⟩

end Langlands.Ngo.Counting
