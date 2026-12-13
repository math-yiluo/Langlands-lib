import Langlands.Geometry.FormalGroup.CartierSeriesSubstitution
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Series families with coefficientwise stabilization -/

noncomputable section
set_option autoImplicit false
open OrderDual
namespace Langlands.DieudonneCovectors.CartierSeries

universe u
variable (R : Type u) [CommRing R]

/-- The subalgebra of eventually constant sequences. -/
def stable : Subalgebra R (ℕ → R) where
  carrier := {x | ∃ a : R, ∃ N : ℕ, ∀ n ≥ N, x n = a}
  algebraMap_mem' r := ⟨r, 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a, i, ha⟩ ⟨b, j, hb⟩
    exact ⟨a+b, max i j, fun n hn => congrArg₂ (· + ·) (ha n (le_of_max_le_left hn))
      (hb n (le_of_max_le_right hn))⟩
  mul_mem' := by
    rintro x y ⟨a, i, ha⟩ ⟨b, j, hb⟩
    exact ⟨a*b, max i j, fun n hn => congrArg₂ (· * ·) (ha n (le_of_max_le_left hn))
      (hb n (le_of_max_le_right hn))⟩

variable {R}

private def last (x : stable R) : R := x.property.choose

private theorem last_spec (x : stable R) : ∃ N, ∀ n ≥ N, x.val n = last x := x.property.choose_spec

private theorem last_unique (x : stable R) (a : R) (N : ℕ) (h : ∀ n ≥ N, x.val n = a) :
    last x = a := by
  obtain ⟨i, hi⟩ := last_spec x
  exact (hi (max i N) (le_max_left ..)).symm.trans (h _ (le_max_right ..))

/-- Evaluation at the eventual value. -/
def eventual (R : Type u) [CommRing R] : stable R →ₐ[R] R where
  toFun := last
  map_zero' := last_unique _ _ 0 fun _ _ => rfl
  map_one' := last_unique _ _ 0 fun _ _ => rfl
  map_add' x y := by
    obtain ⟨i, hi⟩ := last_spec x
    obtain ⟨j, hj⟩ := last_spec y
    apply last_unique _ _ (max i j)
    exact fun n hn => congrArg₂ (· + ·) (hi n (le_of_max_le_left hn)) (hj n (le_of_max_le_right hn))
  map_mul' x y := by
    obtain ⟨i, hi⟩ := last_spec x
    obtain ⟨j, hj⟩ := last_spec y
    apply last_unique _ _ (max i j)
    exact fun n hn => congrArg₂ (· * ·) (hi n (le_of_max_le_left hn)) (hj n (le_of_max_le_right hn))
  commutes' r := last_unique _ _ 0 fun _ _ => rfl

/-- A series with common reverse well ordered support across the entire family,
whose coefficients are eventually constant in the family index. -/
abbrev Family (p : ℕ) (R : Type u) [CommRing R] := C p (stable R)

variable {p : ℕ}

instance : Algebra R (Family p R) :=
  ((algebraMap (stable R) (Family p R)).comp (algebraMap R (stable R))).toAlgebra

variable [Fact p.Prime]

private def specialize (p : ℕ) [Fact p.Prime] (f : stable R →ₐ[R] R) : Family p R →ₐ[R] C p R where
  toRingHom := map p f.toRingHom
  commutes' r := by
    apply ext
    intro q
    change coeff (map p f.toRingHom (algebraMap (stable R) (Family p R)
      (algebraMap R (stable R) r))) q = _
    rw [coeff_map, coeff_algebraMap, coeff_algebraMap]
    split
    · exact f.commutes r
    · exact map_zero _

/-- The series at the `n`th stage. -/
def evaluate (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (n : ℕ) : Family p R →ₐ[R] C p R :=
  specialize p ((Pi.evalAlgHom R (fun _ : ℕ => R) n).comp (stable R).val)

/-- The series of stable coefficients. -/
def limit (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] : Family p R →ₐ[R] C p R :=
  specialize p (eventual R)

@[simp] theorem coeff_evaluate (n : ℕ) (x : Family p R) (q : ℚ) :
    coeff (evaluate p R n x) q = (coeff x q).val n := coeff_map p _ _ _

@[simp] theorem coeff_limit (x : Family p R) (q : ℚ) :
    coeff (limit p R x) q = eventual R (coeff x q) := coeff_map p _ _ _

theorem eventually_coeff (x : Family p R) (q : ℚ) :
    ∃ N, ∀ n ≥ N, coeff (evaluate p R n x) q = coeff (limit p R x) q := by
  simp only [coeff_evaluate, coeff_limit]
  exact last_spec _

theorem evaluate_ext {x y : Family p R} (h : ∀ n, evaluate p R n x = evaluate p R n y) :
    x = y := by
  apply ext
  intro q
  apply Subtype.ext
  funext n
  rw [← coeff_evaluate, ← coeff_evaluate, h]

/-- The constant family with given value. -/
def fixed (p : ℕ) (R : Type u) [CommRing R] : C p R →+* Family p R :=
  map p (algebraMap R (stable R))

@[simp] theorem evaluate_fixed (n : ℕ) (x : C p R) : evaluate p R n (fixed p R x) = x := by
  apply ext
  intro q
  rw [coeff_evaluate, fixed, coeff_map]
  rfl

@[simp] theorem limit_fixed (x : C p R) : limit p R (fixed p R x) = x := by
  apply ext
  intro q
  rw [coeff_limit, fixed, coeff_map]
  exact (eventual R).commutes _

private def sums (x : stable R) (hx : eventual R x = 0) : stable R :=
  ⟨fun n => ∑ i ∈ Finset.range n, x.val i, by
    obtain ⟨N, hN⟩ := last_spec x
    refine ⟨∑ i ∈ Finset.range N, x.val i, N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hz : x.val n = 0 := (hN n hn).trans hx
      dsimp only at ih ⊢
      rw [Finset.sum_range_succ, ih, hz, add_zero]⟩

private theorem sums_ne {x : stable R} {hx} (h : sums x hx ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply h
  apply Subtype.ext
  funext n
  change (∑ _ ∈ Finset.range n, (0 : R)) = 0
  simp

/-- Partial sums of a family whose stable coefficients all vanish. -/
def partialSums (x : Family p R) (hx : limit p R x = 0) : Family p R :=
  ofCoeff p (fun q => sums (coeff x q) (by rw [← coeff_limit, hx, coeff_zero]))
    ((support_pwo x).mono (fun _ h => sums_ne h)) (fun _ h => allowed_of_ne (sums_ne h))

omit [Fact p.Prime] in
theorem coeff_sum {ι : Type*} (s : Finset ι) (x : ι → C p R) (q : ℚ) :
    coeff (∑ i ∈ s, x i) q = ∑ i ∈ s, coeff (x i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

theorem evaluate_partialSums (x : Family p R) (hx : limit p R x = 0) (n : ℕ) :
    evaluate p R n (partialSums x hx) = ∑ i ∈ Finset.range n, evaluate p R i x := by
  apply ext
  intro q
  rcases lt_or_ge q p with hq | hq
  · rw [coeff_evaluate, partialSums, coeff_ofCoeff, ite_eq_left hq, coeff_sum]
    simp only [coeff_evaluate]
    rfl
  · rw [coeff_of_ge _ hq, coeff_of_ge _ hq]

section Moving

variable (t : ℕ → ℚ) (ht : StrictAnti t) (ha : ∀ i, Allowed p (t i)) (r : ℕ → R)

include ht in
private theorem once (q : ℚ) : ∃ N : ℕ, ∀ n ≥ N, (if q = t n then r n else 0) = 0 := by
  by_cases h : ∃ i, q = t i
  · obtain ⟨i, rfl⟩ := h
    exact ⟨i+1, fun n hn => ite_eq_right (ht hn).ne'⟩
  · exact ⟨0, fun n _ => ite_eq_right (fun he => h ⟨n, he⟩)⟩

private def spikes (q : ℚ) : stable R :=
  ⟨fun n => if q = t n then r n else 0, 0, once t ht r q⟩

omit [Fact p.Prime] in
private lemma spikes_ne {q : ℚ} (h : spikes t ht r q ≠ 0) : ∃ i, q = t i := by
  by_contra hn
  apply h
  apply Subtype.ext
  funext n
  exact ite_eq_right fun he => hn ⟨n, he⟩

/-- A single monomial at each stage, with strictly decreasing allowed exponents. -/
def moving (t : ℕ → ℚ) (ht : StrictAnti t) (ha : ∀ i, Allowed p (t i)) (r : ℕ → R) : Family p R :=
  ofCoeff p (spikes t ht r) (by
    have hm : Monotone (fun i => toDual (t i)) := fun _ _ h => ht.antitone h
    have hu : (Set.univ : Set ℕ).IsPWO := Set.isPWO_univ_iff.mpr inferInstance
    apply (hu.image_of_monotone hm).mono
    intro q h
    obtain ⟨i, hi⟩ := spikes_ne t ht r (q := ofDual q) h
    exact ⟨i, Set.mem_univ _, congrArg toDual hi.symm⟩) (by
    intro q h
    obtain ⟨i, rfl⟩ := spikes_ne t ht r h
    exact ha i)

theorem evaluate_moving (n : ℕ) :
    evaluate p R n (moving t ht ha r) = monomial (t n) (ha n) (r n) := by
  apply ext
  intro q
  rw [coeff_evaluate, moving, coeff_ofCoeff, coeff_monomial]
  split <;> rfl

@[simp] theorem limit_moving : limit p R (moving t ht ha r) = 0 := by
  apply ext
  intro q
  rw [coeff_limit, moving, coeff_ofCoeff, coeff_zero]
  split
  · obtain ⟨N, hN⟩ := once t ht r q
    exact last_unique _ _ N hN
  · exact map_zero _

end Moving

end Langlands.DieudonneCovectors.CartierSeries
