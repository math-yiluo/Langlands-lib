import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Rigidity of conjugation for matrices with a primitive residue

Let `O` be an integral domain with a nonzero element `ϖ` and a surjective residue map
`r : O → k` onto a field, whose kernel is `ϖ O`, such that elements with nonzero residue are
units. Let `ζ ∈ M_n(O)` be a matrix whose reduction `ζ̄` satisfies the conditions of
`IsRigidResidue`. If `x ≡ u ζ` and `y ≡ u' ζ` modulo `ϖ^a` with units `u, u'`, and
`g x = y g` for a matrix `g` with nonzero reduction, then `g` is invertible, `g` is congruent
modulo `ϖ^a` to a polynomial in `ζ`, and `u ≡ u'` modulo `ϖ^a`.

This is the congruence argument in the proof of Lemma 2 of Henniart–Herb, Appendix A.2, given
in A.5 (printed p. 189), in a form where the residue conditions chosen here are stated
explicitly (see the paired Markdown).
-/

noncomputable section

open Polynomial

namespace Langlands.BaseChange.ResidueRigidity

universe uO uk un

variable {k : Type uk} [Field k] {n : Type un} [Fintype n] [DecidableEq n]

/-- The residue conditions on `ζ̄ ∈ M_n(k)` used in the rigidity argument:
* `commute_of_commute_pow`: a matrix commuting with `ζ̄^e` commutes with `ζ̄`;
* `mem_of_commute`: a matrix commuting with `ζ̄` is a polynomial in `ζ̄`;
* `isUnit_of_ne_zero`: nonzero polynomials in `ζ̄` are invertible;
* `pow_eq_one`, `natCast_ne_zero`: `ζ̄^M = 1` with `M` invertible in `k`;
* `pow_exponent`: every nonzero scalar `w` satisfies `w^e = 1`. -/
structure IsRigidResidue (ζ : Matrix n n k) (e M : ℕ) : Prop where
  commute_of_commute_pow : ∀ P : Matrix n n k, Commute P (ζ ^ e) → Commute P ζ
  mem_of_commute : ∀ P : Matrix n n k, Commute P ζ → ∃ p : k[X], P = aeval ζ p
  isUnit_of_ne_zero : ∀ p : k[X], aeval ζ p ≠ 0 → IsUnit (aeval ζ p)
  pow_eq_one : ζ ^ M = 1
  natCast_ne_zero : (M : k) ≠ 0
  pow_exponent : ∀ w : k, w ≠ 0 → w ^ e = 1

omit [Fintype n] in
/-- A scalar matrix vanishes only for the zero scalar, in positive size. -/
theorem eq_zero_of_smul_one_eq_zero [Nonempty n] {s : k} (h : s • (1 : Matrix n n k) = 0) :
    s = 0 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrFun (congrFun h i) i
  simpa using this

/-- If `X ζ - ζ X = s ζ` and `ζ^M = 1` with `M` invertible, then `s = 0`. -/
theorem eq_zero_of_commutator [Nonempty n] (ζ X : Matrix n n k) (s : k)
    (h : X * ζ - ζ * X = s • ζ) (M : ℕ) (hM : ζ ^ M = 1) (hMk : (M : k) ≠ 0) : s = 0 := by
  have hXζ : X * ζ = ζ * X + s • ζ := sub_eq_iff_eq_add'.1 h
  have key : ∀ j : ℕ, X * ζ ^ j = ζ ^ j * X + ((j : k) * s) • ζ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hXζ, mul_add, ← mul_assoc,
        Matrix.mul_smul, smul_mul_assoc, Nat.cast_succ, add_mul, one_mul, add_smul]
      abel
  have hj := key M
  rw [hM, mul_one, one_mul] at hj
  have hs : ((M : k) * s) • (1 : Matrix n n k) = 0 := left_eq_add.1 hj
  exact (mul_eq_zero.1 (eq_zero_of_smul_one_eq_zero hs)).resolve_left hMk

section Rigidity

variable {O : Type uO} [CommRing O] [IsDomain O]

/-- The residue data: `ϖ ≠ 0`, the kernel of the surjective residue map `r` is `ϖ O`, and
elements with nonzero residue are units. -/
structure ResidueData (r : O →+* k) (ϖ : O) : Prop where
  ne_zero : ϖ ≠ 0
  map_eq_zero_iff : ∀ a : O, r a = 0 ↔ ϖ ∣ a
  surjective : Function.Surjective r
  isUnit_of_map_ne_zero : ∀ a : O, r a ≠ 0 → IsUnit a

variable {r : O →+* k} {ϖ : O}

omit [IsDomain O] in
theorem map_aeval (ζ : Matrix n n O) (R : O[X]) :
    (aeval ζ R).map r = aeval (ζ.map r) (R.map r) := by
  have hc : (r.mapMatrix : Matrix n n O →+* Matrix n n k).comp (algebraMap O (Matrix n n O)) =
      (algebraMap k (Matrix n n k)).comp r := by
    apply RingHom.ext
    intro a
    ext i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  change r.mapMatrix (aeval ζ R) = _
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, hc, Polynomial.eval₂_map]
  rfl

omit [IsDomain O] [Fintype n] [DecidableEq n] in
theorem map_smul_pow_eq_zero (hR : ResidueData r ϖ) {b : ℕ} (hb : 1 ≤ b) (B : Matrix n n O) :
    (ϖ ^ b • B).map r = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow,
    Matrix.zero_apply]
  have h0 : r ϖ = 0 := (hR.map_eq_zero_iff ϖ).2 dvd_rfl
  rw [h0, zero_pow (by omega), zero_mul]

omit [IsDomain O] [Fintype n] [DecidableEq n] in
theorem exists_eq_smul_of_map_eq_zero (hR : ResidueData r ϖ) {A : Matrix n n O}
    (h : A.map r = 0) : ∃ B : Matrix n n O, A = ϖ • B := by
  have hd : ∀ i j, ϖ ∣ A i j := fun i j =>
    (hR.map_eq_zero_iff _).1 (by simpa using congrFun (congrFun h i) j)
  choose B hB using hd
  exact ⟨Matrix.of B, by ext i j; simp [hB i j]⟩

omit [IsDomain O] in
theorem isUnit_of_isUnit_map (hR : ResidueData r ϖ) {A : Matrix n n O}
    (h : IsUnit (A.map r)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  apply hR.isUnit_of_map_ne_zero
  rw [RingHom.map_det]
  exact h.ne_zero

omit [Fintype n] [DecidableEq n] in
theorem smul_left_cancel (hR : ResidueData r ϖ) {b : ℕ} {A B : Matrix n n O}
    (h : ϖ ^ b • A = ϖ ^ b • B) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (pow_ne_zero b hR.ne_zero) this

omit [IsDomain O] in
theorem commute_aeval_self (ζ : Matrix n n O) (R : O[X]) : Commute (aeval ζ R) ζ := by
  have h := (Commute.refl (X : O[X])).mul_left (Commute.all R X)
  simpa [Commute, SemiconjBy] using congrArg (aeval ζ) (mul_comm R X)

omit [IsDomain O] in
/-- The base step of the rigidity argument: modulo `ϖ`, `g` is an invertible polynomial in
`ζ̄`, and the residues of `u` and `u'` agree. -/
theorem rigidity_base [Nonempty n] (hR : ResidueData r ϖ) {ζ : Matrix n n O} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map r) e M) {x y g : Matrix n n O} {u u' : O} (hu : IsUnit u)
    (hu' : IsUnit u') (hx : (x - u • ζ).map r = 0) (hy : (y - u' • ζ).map r = 0)
    (hg : g * x = y * g) (hg0 : g.map r ≠ 0) :
    IsUnit (g.map r) ∧ (∃ (R : O[X]) (B : Matrix n n O), g - aeval ζ R = ϖ • B) ∧
      r u = r u' := by
  set Z := ζ.map r with hZ
  set gb := g.map r with hgb
  have hxr : x.map r = r u • Z := by
    rw [Matrix.map_sub _ (map_sub r), sub_eq_zero] at hx
    rw [hx]
    ext i j
    simp [hZ]
  have hyr : y.map r = r u' • Z := by
    rw [Matrix.map_sub _ (map_sub r), sub_eq_zero] at hy
    rw [hy]
    ext i j
    simp [hZ]
  have hru : r u ≠ 0 := (hu.map r).ne_zero
  have hru' : r u' ≠ 0 := (hu'.map r).ne_zero
  set w := r u' / r u with hw
  have hw0 : w ≠ 0 := div_ne_zero hru' hru
  have hgZ : gb * Z = w • (Z * gb) := by
    have h1 : gb * (r u • Z) = (r u' • Z) * gb := by
      rw [← hxr, ← hyr, hgb, ← Matrix.map_mul, ← Matrix.map_mul, hg]
    rw [Matrix.mul_smul, Matrix.smul_mul] at h1
    rw [hw, div_eq_mul_inv, mul_comm, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hru, one_smul]
  have hpow : ∀ j : ℕ, gb * Z ^ j = w ^ j • (Z ^ j * gb) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, mul_assoc, hgZ, Matrix.mul_smul,
        smul_smul, ← mul_assoc, ← pow_succ, pow_succ w]
  have hcomm_pow : Commute gb (Z ^ e) := by
    have := hpow e
    rwa [hζ.pow_exponent w hw0, one_smul] at this
  have hcomm : Commute gb Z := hζ.commute_of_commute_pow gb hcomm_pow
  obtain ⟨p, hp⟩ := hζ.mem_of_commute gb hcomm
  have hgu : IsUnit gb := by
    rw [hp]
    exact hζ.isUnit_of_ne_zero p (hp ▸ hg0)
  have hM0 : M ≠ 0 := fun h => hζ.natCast_ne_zero (by simp [h])
  have hZu : IsUnit Z := by
    obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM0
    have h1 := hζ.pow_eq_one
    rw [hM'] at h1
    exact ⟨⟨Z, Z ^ M', by rw [← pow_succ']; exact h1, by rw [← pow_succ]; exact h1⟩, rfl⟩
  have hw1 : w = 1 := by
    by_contra hne
    have h2 : (1 - w) • (Z * gb) = 0 := by
      rw [sub_smul, one_smul, ← hgZ, hcomm.eq, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hne (sub_eq_zero.1 h3).symm
    · exact (hZu.mul hgu).ne_zero h3
  refine ⟨hgu, ?_, ?_⟩
  · obtain ⟨R, hR'⟩ := Polynomial.map_surjective r hR.surjective p
    refine ⟨R, exists_eq_smul_of_map_eq_zero hR ?_⟩
    rw [Matrix.map_sub _ (map_sub r), map_aeval, hR', ← hp, sub_self]
  · rw [hw, div_eq_one_iff_eq hru] at hw1
    exact hw1.symm

/-- The inductive step of the rigidity argument: congruence modulo `ϖ^b` to a polynomial in
`ζ` and `u ≡ u'` modulo `ϖ^b` improve to modulus `ϖ^(b+1)` while `b < a`. -/
theorem rigidity_step [Nonempty n] (hR : ResidueData r ϖ) {ζ : Matrix n n O} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map r) e M) {x y g : Matrix n n O} {u u' : O} (hu : IsUnit u)
    {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) {Bx By : Matrix n n O}
    (hx : x - u • ζ = ϖ ^ a • Bx) (hy : y - u' • ζ = ϖ ^ a • By) (hg : g * x = y * g)
    (hgu : IsUnit (g.map r)) {R : O[X]} {Bg : Matrix n n O}
    (hgR : g - aeval ζ R = ϖ ^ b • Bg) {t : O} (ht : u' - u = ϖ ^ b * t) :
    (∃ (R' : O[X]) (B' : Matrix n n O), g - aeval ζ R' = ϖ ^ (b + 1) • B') ∧
      ∃ t' : O, u' - u = ϖ ^ (b + 1) * t' := by
  set c := aeval ζ R with hcdef
  have hgc : g = c + ϖ ^ b • Bg := by rw [← hgR]; abel
  have hc_map : c.map r = g.map r := by
    rw [hgc, Matrix.map_add _ (map_add r), map_smul_pow_eq_zero hR hb, add_zero]
  have hcu : IsUnit c := isUnit_of_isUnit_map hR (hc_map ▸ hgu)
  set C := hcu.unit
  set ci : Matrix n n O := ((C⁻¹ : (Matrix n n O)ˣ) : Matrix n n O) with hcidef
  have hci_c : ci * c = 1 := C.inv_mul
  have hc_ci : c * ci = 1 := C.mul_inv
  have hcζ : Commute (C : Matrix n n O) ζ := commute_aeval_self ζ R
  have hciζ : Commute ci ζ := hcζ.units_inv_left
  set X := ci * Bg with hXdef
  have hX : ci * g = 1 + ϖ ^ b • X := by
    rw [hgc, mul_add, hci_c, Matrix.mul_smul]
  set y' := ci * y * c with hy'def
  have hciζc : ci * ζ * c = ζ := by rw [hciζ.eq, mul_assoc, hci_c, mul_one]
  have hy' : y' - u' • ζ = ϖ ^ a • (ci * By * c) := by
    have h1 : ci * (u' • ζ) * c = u' • ζ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hciζc]
    rw [hy'def, ← h1, ← sub_mul, ← mul_sub, hy, Matrix.mul_smul, Matrix.smul_mul]
  have heq : (1 + ϖ ^ b • X) * x = y' * (1 + ϖ ^ b • X) := by
    calc (1 + ϖ ^ b • X) * x = ci * g * x := by rw [hX]
      _ = ci * (y * g) := by rw [mul_assoc, hg]
      _ = ci * y * c * (ci * g) := by
        rw [mul_assoc (ci * y) c, ← mul_assoc c ci g, hc_ci, one_mul, mul_assoc]
      _ = y' * (1 + ϖ ^ b • X) := by rw [hX]
  have h2 : x + ϖ ^ b • (X * x) = y' + ϖ ^ b • (y' * X) := by
    have := heq
    rwa [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul] at this
  have hd1 : ϖ ^ b • (X * x - y' * X) = y' - x := by
    rw [smul_sub]
    have := congrArg (fun z => z - x - ϖ ^ b • (y' * X)) h2
    convert this using 1 <;> abel
  have hab : ϖ ^ a = ϖ ^ b * ϖ ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba.le]
  set D := ci * By * c - Bx with hDdef
  have hd2 : y' - x = ϖ ^ b • (t • ζ + ϖ ^ (a - b) • D) := by
    have e1 : x = u • ζ + ϖ ^ a • Bx := by rw [← hx]; abel
    have e2 : y' = u' • ζ + ϖ ^ a • (ci * By * c) := by rw [← hy']; abel
    have e3 : u' = u + ϖ ^ b * t := by rw [← ht]; ring
    rw [e1, e2, e3, hab, hDdef]
    simp only [add_smul, mul_smul, smul_add, smul_sub]
    abel
  have hcancel : X * x - y' * X = t • ζ + ϖ ^ (a - b) • D :=
    smul_left_cancel hR (hd1.trans hd2)
  -- reduction modulo `ϖ`
  set Z := ζ.map r with hZ
  set Xb := X.map r with hXb
  have hab1 : 1 ≤ a - b := by omega
  have hxr : x.map r = r u • Z := by
    have e1 : x = u • ζ + ϖ ^ a • Bx := by rw [← hx]; abel
    rw [e1, Matrix.map_add _ (map_add r), map_smul_pow_eq_zero hR (by omega), add_zero]
    ext i j
    simp [hZ]
  have hru' : r u' = r u := by
    have e3 : u' = u + ϖ ^ b * t := by rw [← ht]; ring
    have h0 : r ϖ = 0 := (hR.map_eq_zero_iff ϖ).2 dvd_rfl
    rw [e3, map_add, map_mul, map_pow, h0, zero_pow (by omega), zero_mul, add_zero]
  have hy'r : y'.map r = r u • Z := by
    have e2 : y' = u' • ζ + ϖ ^ a • (ci * By * c) := by rw [← hy']; abel
    rw [e2, Matrix.map_add _ (map_add r), map_smul_pow_eq_zero hR (by omega), add_zero, ← hru']
    ext i j
    simp [hZ]
  have hred : Xb * (r u • Z) - (r u • Z) * Xb = r t • Z := by
    have := congrArg (Matrix.map · r) hcancel
    have h3 : (X * x).map r = Xb * x.map r := Matrix.map_mul
    have h4 : (y' * X).map r = y'.map r * Xb := Matrix.map_mul
    rw [Matrix.map_sub _ (map_sub r), h3, h4, hxr, hy'r,
      Matrix.map_add _ (map_add r), map_smul_pow_eq_zero hR hab1, add_zero] at this
    rw [this]
    ext i j
    simp [hZ]
  have hru : r u ≠ 0 := (hu.map r).ne_zero
  have hcomm' : Xb * Z - Z * Xb = (r t / r u) • Z := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] at hred
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← hred, smul_smul, inv_mul_cancel₀ hru, one_smul]
  have hs0 := eq_zero_of_commutator Z Xb _ hcomm' M hζ.pow_eq_one hζ.natCast_ne_zero
  have hrt : r t = 0 := by
    rcases div_eq_zero_iff.1 hs0 with h | h
    · exact h
    · exact absurd h hru
  obtain ⟨t', ht'⟩ := (hR.map_eq_zero_iff t).1 hrt
  refine ⟨?_, ⟨t', by rw [ht, ht', pow_succ, mul_assoc]⟩⟩
  -- `X̄` commutes with `ζ̄`, hence is a polynomial in `ζ̄`
  have hXcomm : Commute Xb Z := by
    rw [hs0, zero_smul, sub_eq_zero] at hcomm'
    exact hcomm'
  obtain ⟨p, hp⟩ := hζ.mem_of_commute Xb hXcomm
  obtain ⟨R₁, hR₁⟩ := Polynomial.map_surjective r hR.surjective p
  obtain ⟨B₁, hB₁⟩ := exists_eq_smul_of_map_eq_zero hR (A := X - aeval ζ R₁) (by
    rw [Matrix.map_sub _ (map_sub r), map_aeval, hR₁, ← hp, sub_self])
  refine ⟨R + Polynomial.C (ϖ ^ b) * (R * R₁), c * B₁, ?_⟩
  have hXe : X = aeval ζ R₁ + ϖ • B₁ := by rw [← hB₁]; abel
  have hg' : g = c * (1 + ϖ ^ b • X) := by rw [← hX, ← mul_assoc, hc_ci, one_mul]
  rw [hg', hXe, map_add, map_mul, map_mul, aeval_C, ← hcdef, mul_add, mul_one, Matrix.mul_smul,
    mul_add, Matrix.mul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add,
    smul_smul, ← pow_succ]
  abel

/-- **Rigidity of conjugation.** Let `x ≡ u ζ` and `y ≡ u' ζ` modulo `ϖ^a` (`a ≥ 1`) with
units `u, u'`, and let `g x = y g` where `g` has nonzero reduction. Then `g` is invertible,
`g ≡ R(ζ)` modulo `ϖ^a` for a polynomial `R`, and `u' ≡ u` modulo `ϖ^a`. -/
theorem rigidity [Nonempty n] (hR : ResidueData r ϖ) {ζ : Matrix n n O} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map r) e M) {x y g : Matrix n n O} {u u' : O} (hu : IsUnit u)
    (hu' : IsUnit u') {a : ℕ} (ha : 1 ≤ a) {Bx By : Matrix n n O}
    (hx : x - u • ζ = ϖ ^ a • Bx) (hy : y - u' • ζ = ϖ ^ a • By) (hg : g * x = y * g)
    (hg0 : g.map r ≠ 0) :
    IsUnit g ∧ (∃ (R : O[X]) (B : Matrix n n O), g - aeval ζ R = ϖ ^ a • B) ∧
      ∃ t : O, u' - u = ϖ ^ a * t := by
  obtain ⟨hgu, ⟨R₀, B₀, hR₀⟩, hru⟩ := rigidity_base hR hζ hu hu'
    (by rw [hx]; exact map_smul_pow_eq_zero hR ha Bx)
    (by rw [hy]; exact map_smul_pow_eq_zero hR ha By) hg hg0
  refine ⟨isUnit_of_isUnit_map hR hgu, ?_⟩
  have key : ∀ b : ℕ, 1 ≤ b → b ≤ a →
      (∃ (R : O[X]) (B : Matrix n n O), g - aeval ζ R = ϖ ^ b • B) ∧
        ∃ t : O, u' - u = ϖ ^ b * t := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨R₀, B₀, by rw [pow_one]; exact hR₀⟩, ?_⟩
      have : r (u' - u) = 0 := by rw [map_sub, hru, sub_self]
      obtain ⟨t, ht⟩ := (hR.map_eq_zero_iff _).1 this
      exact ⟨t, by rw [pow_one]; exact ht⟩
    | succ b hb ih =>
      intro hba
      obtain ⟨⟨R, B, hRB⟩, t, ht⟩ := ih (by omega)
      exact rigidity_step hR hζ hu hb (by omega) hx hy hg hgu hRB ht
  exact key a ha le_rfl

end Rigidity

end Langlands.BaseChange.ResidueRigidity
