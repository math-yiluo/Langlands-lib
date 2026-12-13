import Langlands.Algebra.ArtinHasseGhost
import Mathlib.RingTheory.WittVector.Basic

/-! # The p-typical projection of ordinary power series -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  (a : ℤ_[p] →+* R)

/-- The factor `Eₚ(x X^d)` for positive `d`, with the empty factor at zero. -/
def piece (x : R) (d : ℕ) : R⟦X⟧ :=
  if h : d = 0 then 1 else expand d h (rescale x (PowerSeries.map a (series p)))

@[simp] theorem piece_constant (x : R) (d : ℕ) : constantCoeff (piece a x d) = 1 := by
  unfold piece
  split
  · exact map_one _
  rw [constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_map,
    coeff_zero_eq_constantCoeff_apply, series_constant, map_one, pow_zero, one_mul]

private theorem coeff_piece_sub (x : R) {d i : ℕ} (hd : d ≠ 0) (hi : i ≤ d) :
    coeff i (piece a x d - 1) = if i = d then x else 0 := by
  rw [map_sub]
  by_cases h : i = d
  · subst i
    rw [ite_eq_left rfl, piece, dite_eq_right hd, coeff_expand, ite_eq_left (dvd_refl _),
      Nat.div_self (Nat.pos_of_ne_zero hd), coeff_rescale, coeff_map, series_linear, map_one,
      pow_one, mul_one, coeff_one, ite_eq_right hd, sub_zero]
  rw [ite_eq_right h]
  by_cases e : i = 0
  · rw [e, coeff_zero_eq_constantCoeff_apply, piece_constant, coeff_one, ite_eq_left rfl, sub_self]
  rw [piece, dite_eq_right hd, coeff_expand_of_not_dvd _ _ _
    (fun h' => h (le_antisymm hi (Nat.le_of_dvd (Nat.pos_of_ne_zero e) h'))),
    coeff_one, ite_eq_right e, sub_zero]

/-- The successive approximation obtained by correcting one degree at a time. -/
def approx (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n+1 => approx f n * piece a (coeff (n+1) f - coeff (n+1) (approx f n)) (n+1)

/-- The coordinate of the Artin–Hasse factor at a given degree, used in positive degrees. -/
def coord (f : R⟦X⟧) (n : ℕ) : R := coeff n f - coeff n (approx a f (n-1))

/-- Keep the coordinates at powers of `p`. -/
def projection (f : R⟦X⟧) : WittVector p R := WittVector.mk p fun i => coord a f (p^i)

@[simp] theorem approx_constant (f : R⟦X⟧) (n : ℕ) : constantCoeff (approx a f n) = 1 := by
  induction n with
  | zero => simp [approx]
  | succ n ih => rw [approx, map_mul, piece_constant, ih, one_mul]

theorem coeff_approx {f : R⟦X⟧} (hf : constantCoeff f = 1) (n i : ℕ) (hi : i ≤ n) :
    coeff i (approx a f n) = coeff i f := by
  induction n generalizing i with
  | zero => simp [Nat.eq_zero_of_le_zero hi, approx, coeff_zero_eq_constantCoeff_apply, hf]
  | succ n ih =>
    let x := coeff (n+1) f - coeff (n+1) (approx a f n)
    have he : coeff i (approx a f (n+1)) - coeff i (approx a f n) =
        if i = n+1 then x else 0 := by
      rw [← map_sub, approx, ← mul_sub_one, coeff_mul]
      by_cases h : i = n+1
      · subst i
        rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (0,n+1) (by simp)]
        · rw [coeff_zero_eq_constantCoeff_apply, approx_constant, one_mul,
            coeff_piece_sub a _ (Nat.succ_ne_zero _) le_rfl, ite_eq_left rfl]
        intro b hb hne
        have e := Finset.mem_antidiagonal.mp hb
        rw [coeff_piece_sub a _ (Nat.succ_ne_zero _) (by omega), ite_eq_right (by
          intro h'
          exact hne (Prod.ext (by dsimp; omega) h')), mul_zero]
      rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro b hb
      have e := Finset.mem_antidiagonal.mp hb
      rw [coeff_piece_sub a _ (Nat.succ_ne_zero _) (by omega), ite_eq_right (by omega), mul_zero]
    split at he
    · rename_i h
      subst i
      exact sub_left_inj.mp he
    · exact (sub_eq_zero.mp he).trans (ih i (by omega))

theorem map_piece (b : R →+* S) (x : R) (d : ℕ) :
    PowerSeries.map b (piece a x d) = piece (b.comp a) (b x) d := by
  unfold piece
  split
  · exact map_one _
  rw [map_expand, ← rescale_map, PowerSeries.map_comp, RingHom.comp_apply]

theorem map_approx (b : R →+* S) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.map b (approx a f n) = approx (b.comp a) (PowerSeries.map b f) n := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx, map_mul, map_piece, map_sub, ← coeff_map, ← coeff_map, ih, approx]

theorem map_coord (b : R →+* S) (f : R⟦X⟧) (n : ℕ) :
    b (coord a f n) = coord (b.comp a) (PowerSeries.map b f) n := by
  rw [coord, map_sub, ← coeff_map, ← coeff_map, map_approx, coord]

theorem map_projection (b : R →+* S) (f : R⟦X⟧) :
    WittVector.map b (projection a f) = projection (b.comp a) (PowerSeries.map b f) := by
  ext n
  exact map_coord a b f _

theorem approx_prod (f : R⟦X⟧) (n : ℕ) : approx a f n =
    ∏ i ∈ Finset.range (n+1), piece a (coord a f i) i := by
  induction n with
  | zero => simp [approx, piece]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, approx]
    rfl

private theorem ghost_piece (x : R) {d : ℕ} (hd : d ≠ 0) :
    ghost (piece a x d) = d * expand d hd
      (rescale x (PowerSeries.map a (ghost (series p)))) := by
  have he : constantCoeff (PowerSeries.map a (series p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      series_constant, map_one]
  rw [piece, dite_eq_right hd, ghost_expand _ _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      he, pow_zero, one_mul]), ghost_rescale _ he, ghost_map _ (series_constant _)]

private theorem ghost_piece_pow (x : R) {i n : ℕ} (hi : i ≤ n) :
    coeff (p ^ n) (ghost (piece a x (p ^ i))) = (p : R)^i * x^(p^(n-i)) := by
  have hp := (Fact.out : p.Prime)
  have he : p ^ n = p ^ i * p ^ (n-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [ghost_piece _ _ (pow_ne_zero i hp.ne_zero), coeff_natCast_mul, he, coeff_expand_mul,
    coeff_rescale, coeff_map, series_ghost _ _ (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_pow_self hp, Nat.div_self (pow_pos hp.pos _), ite_eq_left rfl,
    map_one, mul_one, Nat.cast_pow]

/-- The ghost of the projection is the restriction of the logarithmic derivative
multiplied by `X` to degrees that are powers of `p`. -/
theorem ghost_projection {f : R⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    WittVector.ghostComponent n (projection a f) = coeff (p ^ n) (ghost f) := by
  have hp := (Fact.out : p.Prime)
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← ghost_congr
    (approx_constant a f (p^n)) hf _ (coeff_approx a hf _), approx_prod,
    ghost_prod _ _ (fun d => piece_constant a _ d), map_sum]
  let s := (Finset.range (n+1)).image (fun i => p^i)
  have hs (d : ℕ) : d ∈ s ↔ d ∣ p^n := by
    simp only [s, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, Nat.dvd_prime_pow hp,
      eq_comm (a := d)]
  have hsub : s ⊆ Finset.range (p^n+1) := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.le_of_dvd (pow_pos hp.pos n) ((hs d).mp hd)))
  rw [← Finset.sum_subset hsub, Finset.sum_image (pow_right_strictMono₀ hp.one_lt).injective.injOn]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (ghost_piece_pow a _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
  intro d _ hd
  have hnd := mt (hs d).mpr hd
  by_cases e : d = 0
  · simp [e, piece]
  rw [ghost_piece _ _ e, coeff_natCast_mul, coeff_expand_of_not_dvd _ _ _ hnd, mul_zero]

private theorem projection_mul_field {T : Type*} [Field T] [CharZero T] (b : ℤ_[p] →+* T)
    {f g : T⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    projection b (f * g) = projection b f + projection b g := by
  let _ : Invertible (p : T) := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply (WittVector.ghostEquiv p T).injective
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  rw [map_add, ghost_projection b hf, ghost_projection b hg,
    ghost_projection b (by rw [map_mul, hf, hg, one_mul]), ghost_mul hf hg, map_add]

private theorem projection_mul_domain [IsDomain R] [CharZero R]
    {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    projection a (f * g) = projection a f + projection a g := by
  let b := algebraMap R (FractionRing R)
  apply WittVector.map_injective b (IsFractionRing.injective R (FractionRing R))
  rw [map_add, map_projection, map_projection, map_projection, map_mul]
  apply projection_mul_field
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_one]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg, map_one]

/-- Multiplication of normalized power series induces addition of the Witt vectors
obtained by projection, without a torsion-freeness hypothesis. -/
theorem projection_mul {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    projection a (f * g) = projection a f + projection a g := by
  let A := MvPolynomial (Bool × ℕ) ℤ_[p]
  let U (i : Bool) : PowerSeries A := PowerSeries.mk fun n =>
    if n = 0 then 1 else MvPolynomial.X (i, n)
  have hu (i : Bool) : constantCoeff (U i) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [U, coeff_mk]
  let b : ℤ_[p] →+* A := MvPolynomial.C
  let e : A →+* R := MvPolynomial.eval₂Hom a fun z => coeff z.2 (if z.1 then f else g)
  have eb : e.comp b = a := by ext z; exact MvPolynomial.eval₂Hom_C _ _ _
  have es (i : Bool) : PowerSeries.map e (U i) = if i then f else g := by
    ext n
    rw [coeff_map]
    by_cases h : n = 0
    · cases i <;> simp [h, U, coeff_mk, coeff_zero_eq_constantCoeff_apply, hf, hg]
    simp only [U, coeff_mk, ite_eq_right h]
    exact MvPolynomial.eval₂Hom_X' _ _ (i, n)
  have he := congrArg (WittVector.map e) (projection_mul_domain b (hu true) (hu false))
  rw [map_add, map_projection, map_projection, map_projection, eb, map_mul, es, es] at he
  exact he

end Langlands.ArtinHasse
