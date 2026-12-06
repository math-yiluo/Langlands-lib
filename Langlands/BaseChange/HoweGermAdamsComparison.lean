import Langlands.Group.GL.Blocks
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Adams comparison from the recurrence of parahoric coefficients -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MvPolynomial

universe u

/-- Read the positive exponents of a monomial in order as the parts of a block shape. -/
def exponentBlockShape {N n : ℕ} (a : Fin N →₀ ℕ) (ha : a.degree = n) : BlockShape n where
  length := a.support.card
  size i := a (a.support.orderEmbOfFin rfl i)
  positive i := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (a.support.orderEmbOfFin_mem rfl i))
  sum_eq := by
    calc
      _ = ∑ i ∈ Finset.univ.map (a.support.orderEmbOfFin rfl).toEmbedding, a i :=
        (Finset.sum_map _ _ _).symm
      _ = a.degree := by rw [Finset.map_orderEmbOfFin_univ, Finsupp.degree_apply]
      _ = n := ha

private theorem blockShape_eq_of_sizes {n : ℕ} {a b : BlockShape n}
    (hlen : a.length = b.length)
    (hsize : ∀ (i : Fin a.length) (j : Fin b.length), (i : ℕ) = j → a.size i = b.size j) :
    a = b := by
  cases a with
  | mk la sa pa ha =>
    cases b with
    | mk lb sb pb hb =>
      change la = lb at hlen
      subst lb
      have hs : sa = sb := funext fun i => hsize i i rfl
      subst sb
      rfl

private theorem exponent_degree_nsmul {N : ℕ} (a : Fin N →₀ ℕ) (f : ℕ) :
    (f • a).degree = f * a.degree := by
  simp only [map_nsmul, nsmul_eq_mul, Nat.cast_id]

private theorem exponent_index_eq {N : ℕ} {s t : Finset (Fin N)} (h : s = t)
    {i : Fin s.card} {j : Fin t.card} (hij : (i : ℕ) = j) :
    s.orderEmbOfFin rfl i = t.orderEmbOfFin rfl j := by
  subst t
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr hij

/-- The degree-wise coefficient comparison in Waldspurger VII 2. Upper and lower
polynomial coefficients are the corresponding test values on block shapes.
The upper tests vanish outside the divisible shapes, and on each divisible
shape the lower test uses the quotient of every block size by `f`. -/
def HoweGermAdamsComparisonStatement : Prop :=
  ∀ (R : Type u) [CommSemiring R] (N n m f : ℕ), 0 < f → f * m = n →
  ∀ (P Q : MvPolynomial (Fin N) R), P.IsHomogeneous n → Q.IsHomogeneous m →
    ∀ (upper : BlockShape n → R) (lower : BlockShape m → R),
      (∀ a (ha : a.degree = n), P.coeff a = upper (exponentBlockShape a ha)) →
      (∀ b (hb : b.degree = m), Q.coeff b = lower (exponentBlockShape b hb)) →
      (∀ α,
        ((¬ ∀ i, f ∣ α.size i) → upper α = 0) ∧
        ((∀ i, f ∣ α.size i) →
          ∃ β : BlockShape m, β.length = α.length ∧
            (∀ (i : Fin β.length) (j : Fin α.length), (i : ℕ) = j → f * β.size i = α.size j) ∧
            upper α = lower β)) →
      P = expand f Q

/-- Compare coefficients of the upper polynomial with those of the expanded lower polynomial. -/
theorem howeGermAdamsComparison : HoweGermAdamsComparisonStatement := by
  classical
  intro R _ N n m f hf hnm P Q hP hQ upper lower hUpper hLower hRec
  have hExpand : (expand f Q).IsHomogeneous n := by
    intro a ha
    have hmem := mem_support_iff.mpr ha
    rw [support_expand Q hf.ne'] at hmem
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
    change Finsupp.weight (fun _ : Fin N => (1 : ℕ)) (f • b) = n
    rw [← Finsupp.degree_eq_weight_one, exponent_degree_nsmul, Finsupp.degree_apply,
      ← hQ.degree_eq_sum_deg_support hb, hnm]
  ext a
  by_cases ha : a.degree = n
  · let α := exponentBlockShape a ha
    obtain ⟨hzero, heq⟩ := hRec α
    by_cases hdiv : ∀ i, f ∣ a i
    · let b := a.mapRange (fun k => k / f) (Nat.zero_div f)
      have hab : f • b = a := by
        ext i
        change f * (a i / f) = a i
        rw [mul_comm, Nat.div_mul_cancel (hdiv i)]
      have hb : b.degree = m := by
        apply Nat.eq_of_mul_eq_mul_left hf
        rw [← exponent_degree_nsmul, hab, ha, hnm]
      have hs : a.support = b.support := by
        rw [← hab]
        ext i
        simp [Finsupp.mem_support_iff, hf.ne']
      obtain ⟨β, hlen, hsize, hvalue⟩ := heq (fun i => hdiv (a.support.orderEmbOfFin rfl i))
      have hβ : β = exponentBlockShape b hb := by
        have hlen' : α.length = (exponentBlockShape b hb).length :=
          congrArg Finset.card hs
        apply blockShape_eq_of_sizes (hlen.trans hlen')
        intro i j hij
        let k := finCongr hlen i
        have hindex : a.support.orderEmbOfFin rfl k = b.support.orderEmbOfFin rfl j :=
          exponent_index_eq hs hij
        have hmul := hsize i k rfl
        change f * β.size i = a (a.support.orderEmbOfFin rfl k) at hmul
        rw [hindex] at hmul
        have happ : f * b (b.support.orderEmbOfFin rfl j) = a (b.support.orderEmbOfFin rfl j) :=
          congrArg (fun x : Fin N →₀ ℕ => x (b.support.orderEmbOfFin rfl j)) hab
        exact Nat.eq_of_mul_eq_mul_left hf (hmul.trans happ.symm)
      calc
        P.coeff a = upper α := hUpper a ha
        _ = lower β := hvalue
        _ = Q.coeff b := by rw [hβ, hLower b hb]
        _ = (expand f Q).coeff a := by rw [← hab, coeff_expand_smul f hf.ne']
    · obtain ⟨i, hi⟩ := not_forall.mp hdiv
      have hiMem : i ∈ a.support := by
        apply Finsupp.mem_support_iff.mpr
        intro h
        exact hi (h ▸ dvd_zero f)
      let j := (a.support.orderIsoOfFin rfl).symm ⟨i, hiMem⟩
      have hij : a.support.orderEmbOfFin rfl j = i :=
        congrArg Subtype.val ((a.support.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiMem⟩)
      rw [hUpper a ha, coeff_expand_of_not_dvd Q hi]
      apply hzero
      intro hall
      have hj := hall j
      change f ∣ a (a.support.orderEmbOfFin rfl j) at hj
      exact hi (hij ▸ hj)
  · rw [hP.coeff_eq_zero ha, hExpand.coeff_eq_zero ha]

/-- Substituting `Xᵢ ^ f` for `Xᵢ` sends the `k`th power sum to the `(f * k)`th one. -/
theorem howeGerm_expand_psum {R : Type*} [CommSemiring R] (N f k : ℕ) :
    expand f (psum (Fin N) R k) = psum (Fin N) R (f * k) := by
  simp only [psum, map_sum, map_pow, expand_X, pow_mul]

end Langlands.BaseChange
