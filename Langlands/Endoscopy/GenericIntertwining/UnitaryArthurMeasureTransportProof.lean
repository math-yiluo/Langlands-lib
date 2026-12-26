import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasureStatement
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport
import Langlands.Cohomology.Continuous.InnerConjugation

/-! # Proof of `UnitaryArthurMeasureTransportStatement` -/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

namespace UnitaryArthurMeasureTransport

/-! ### Matrix algebra of the unitary group -/

section Algebra

open QuasiSplitUnitary ClassicalTits UnitaryArthurMeasure
open SplitBC (Family size)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) (n : ℕ)

local notation "J" => Shimura.KottwitzDual.signedAntidiagonal (size b n) E.Carrier

theorem map_conj_mul (A B : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier) :
    (A * B).map (conjugation F E) = A.map (conjugation F E) * B.map (conjugation F E) := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

theorem conj_conj (x : E.Carrier) : conjugation F E (conjugation F E x) = x := by
  have h := congrArg (fun φ : E.Carrier ≃ₐ[F.Carrier] E.Carrier => φ x) (conjugation_sq F E)
  simpa using h

/-- The matrix `g` of an element of the unitary group satisfies `σ(g)ᵀ J g = J`. -/
theorem unitary_relation (g : points F E b n) :
    ((g.val.val).map (conjugation F E))ᵀ * J * g.val.val = J :=
  (mem_groupOf_iff_conjTranspose (conjugation F E) (conjugation_sq F E) g.val).mp g.property

/-- Conjugation by a unitary matrix commutes with the projection `skew`. -/
theorem skew_conj {T V A : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier}
    (hTV : T * V = 1) (hVT : V * T = 1)
    (hT : (T.map (conjugation F E))ᵀ * J * T = J) (hV : (V.map (conjugation F E))ᵀ * J * V = J) :
    T * skew F E b n A * V = skew F E b n (T * A * V) := by
  have hJ1 : J * Jᵀ = 1 := Shimura.KottwitzDual.signedAntidiagonal_mul_transpose _ _
  have hJ2 : Jᵀ * J = 1 := Shimura.KottwitzDual.signedAntidiagonal_transpose_mul _ _
  have h1 : J * V = (T.map (conjugation F E))ᵀ * J := by
    calc J * V = ((T.map (conjugation F E))ᵀ * J * T) * V := by rw [hT]
      _ = (T.map (conjugation F E))ᵀ * J * (T * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTV, Matrix.mul_one]
  have h3 : (V.map (conjugation F E))ᵀ * J = J * T := by
    calc (V.map (conjugation F E))ᵀ * J = ((V.map (conjugation F E))ᵀ * J * V) * T := by
          rw [Matrix.mul_assoc _ V T, hVT, Matrix.mul_one]
      _ = J * T := by rw [hV]
  have h2 : T * Jᵀ = Jᵀ * (V.map (conjugation F E))ᵀ := by
    calc T * Jᵀ = Jᵀ * J * T * Jᵀ := by rw [hJ2, Matrix.one_mul]
      _ = Jᵀ * (J * T) * Jᵀ := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * ((V.map (conjugation F E))ᵀ * J) * Jᵀ := by rw [h3]
      _ = Jᵀ * (V.map (conjugation F E))ᵀ * (J * Jᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ1, Matrix.mul_one]
  simp only [skew, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  calc T * (Jᵀ * (A.map (conjugation F E))ᵀ * J) * V
      = (T * Jᵀ) * (A.map (conjugation F E))ᵀ * (J * V) := by simp only [Matrix.mul_assoc]
    _ = Jᵀ * (V.map (conjugation F E))ᵀ * (A.map (conjugation F E))ᵀ *
          ((T.map (conjugation F E))ᵀ * J) := by rw [h1, h2]
    _ = Jᵀ * ((T * A * V).map (conjugation F E))ᵀ * J := by
        rw [map_conj_mul, map_conj_mul, Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

theorem skew_smul {r : E.Carrier} (hr : conjugation F E r = r)
    (A : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier) :
    skew F E b n (r • A) = r • skew F E b n A := by
  ext i j
  simp [skew, Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, Matrix.sub_apply, hr,
    mul_sub, mul_left_comm, mul_assoc]

theorem antidiag_single (k l : Fin (size b n)) (c : E.Carrier) :
    Jᵀ * Matrix.single l k c * J =
      Matrix.single (Fin.rev l) (Fin.rev k) ((-1) ^ (k.val + l.val) * c) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single k
    (fun y _ hy => by simp [Matrix.mul_single_apply_of_ne (hbj := hy)]) (by simp),
    Matrix.mul_single_apply_same]
  simp only [Matrix.transpose_apply, Shimura.KottwitzDual.signedAntidiagonal, Matrix.single_apply]
  by_cases hi : i = Fin.rev l <;> by_cases hj : j = Fin.rev k
  · subst hi hj; simp [pow_add]; ring
  · simp [hi, hj, Ne.symm hj]
  · simp [hi, Ne.symm hi]
  · simp [hi, Ne.symm hi]

theorem neg_one_pow_rev {R : Type*} [Ring R] {N : ℕ} (k l : Fin N) :
    ((-1 : R) ^ ((Fin.rev l).val + (Fin.rev k).val)) = (-1) ^ (k.val + l.val) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k.val + l.val)]
  congr 1
  simp only [Fin.val_rev]
  have := k.isLt
  have := l.isLt
  omega

theorem map_single (k l : Fin (size b n)) (c : E.Carrier) :
    (Matrix.single k l c).map (conjugation F E) = Matrix.single k l (conjugation F E c) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- `skew (c E_{kl}) = c E_{kl} - (-1)^{k+l} σ(c) E_{l'k'}`. -/
theorem skew_single (k l : Fin (size b n)) (c : E.Carrier) :
    skew F E b n (Matrix.single k l c) = Matrix.single k l c -
      Matrix.single (Fin.rev l) (Fin.rev k) ((-1) ^ (k.val + l.val) * conjugation F E c) := by
  rw [skew, map_single, Matrix.transpose_single, antidiag_single]

/-- The positions `(k, l)` and `(l', k')` give the same vectors under `skew`. -/
theorem skew_flip (k l : Fin (size b n)) (c : E.Carrier) :
    skew F E b n (Matrix.single k l c) = skew F E b n (Matrix.single (Fin.rev l) (Fin.rev k)
      (-((-1) ^ (k.val + l.val) * conjugation F E c))) := by
  rw [skew_single, skew_single, Fin.rev_rev, Fin.rev_rev, neg_one_pow_rev]
  have hσ : conjugation F E (-((-1) ^ (k.val + l.val) * conjugation F E c)) =
      -((-1) ^ (k.val + l.val) * c) := by
    simp [conj_conj]
  rw [hσ]
  have h2 : ((-1 : E.Carrier) ^ (k.val + l.val)) * (-((-1) ^ (k.val + l.val) * c)) = -c := by
    have h1 : ((-1 : E.Carrier) ^ (k.val + l.val)) * (-1) ^ (k.val + l.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    rw [mul_neg, ← mul_assoc, h1, one_mul]
  rw [h2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> ring

theorem traceZero_spec :
    traceZero F E ≠ 0 ∧ conjugation F E (traceZero F E) = -traceZero F E := by
  apply Classical.epsilon_spec (p := fun e : E.Carrier => e ≠ 0 ∧ conjugation F E e = -e)
  obtain ⟨x, hx⟩ : ∃ x, conjugation F E x ≠ x := by
    by_contra h
    push Not at h
    exact conjugation_ne_one F E (AlgEquiv.ext fun x => by simpa using h x)
  refine ⟨x - conjugation F E x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
  rw [map_sub, conj_conj]
  ring

end Algebra

/-! ### The type `A` Tits matrices -/

section Tits

variable {K : Type*} [Field K] {N : ℕ} (a : ClassicalTits.Signed N)

/-- The type `A` Tits matrix of `a`, indexed by `Fin N`. -/
def titsA (K : Type*) [Field K] (a : ClassicalTits.Signed N) : Matrix (Fin N) (Fin N) K :=
  ClassicalTits.matrix .linear K a

/-- The row of the nonzero entry in column `j` of `titsA K a`. -/
def titsRow (a : ClassicalTits.Signed N) (j : Fin N) : Fin N :=
  ClassicalTits.row .linear a j

/-- The nonzero entry in column `j` of `titsA K a`. -/
def titsCoeff (K : Type*) [Field K] (a : ClassicalTits.Signed N) (j : Fin N) : K :=
  ClassicalTits.coeff .linear K a j

theorem titsA_apply (i j : Fin N) :
    titsA K a i j = if titsRow a j = i then titsCoeff K a j else 0 := rfl

theorem titsCoeff_eq (j : Fin N) :
    titsCoeff K a j = (-1) ^ ClassicalTits.crossings a j := by
  unfold titsCoeff ClassicalTits.coeff
  rw [dite_eq_left_of_eq_true (eq_true (show j.val < N from j.isLt))]
  simp [ClassicalTits.leading]

theorem titsCoeff_mul_self (j : Fin N) : titsCoeff K a j * titsCoeff K a j = 1 := by
  rw [titsCoeff_eq, ← pow_add, ← two_mul, pow_mul]
  simp

theorem mul_titsA_apply (B : Matrix (Fin N) (Fin N) K) (i l : Fin N) :
    (B * titsA K a) i l = B i (titsRow a l) * titsCoeff K a l := by
  simp [Matrix.mul_apply, titsA_apply, mul_ite]

theorem titsRow_injective {V : Matrix (Fin N) (Fin N) K} (hVT : V * titsA K a = 1) :
    Function.Injective (titsRow a) := by
  intro j l hjl
  by_contra hne
  have h1 := congrFun (congrFun hVT j) j
  have h2 := congrFun (congrFun hVT j) l
  rw [mul_titsA_apply, Matrix.one_apply_eq] at h1
  rw [mul_titsA_apply, Matrix.one_apply_ne hne, ← hjl] at h2
  have hs : titsCoeff K a l ≠ 0 := by
    intro h0
    have := titsCoeff_mul_self a (K := K) l
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h0 := (mul_eq_zero.mp h2).resolve_right hs
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem titsA_mul_single (k l : Fin N) (c : K) :
    titsA K a * Matrix.single k l c = titsCoeff K a k • Matrix.single (titsRow a k) l c := by
  ext i m
  by_cases hm : m = l
  · subst hm
    rw [Matrix.mul_single_apply_same, titsA_apply]
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [Matrix.mul_single_apply_of_ne (hbj := hm)]
    simp [Ne.symm hm]

theorem single_mul_titsA (hr : Function.Injective (titsRow a)) (k l : Fin N) (c : K) :
    Matrix.single (titsRow a k) (titsRow a l) c * titsA K a =
      titsCoeff K a l • Matrix.single (titsRow a k) l c := by
  ext i m
  rw [mul_titsA_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, hr.eq_iff]
  split_ifs <;> simp_all [mul_comm]

/-- Conjugation of a matrix unit by an invertible type `A` Tits matrix. -/
theorem titsA_conj_single {V : Matrix (Fin N) (Fin N) K}
    (hTV : titsA K a * V = 1) (hVT : V * titsA K a = 1) (k l : Fin N) (c : K) :
    titsA K a * Matrix.single k l c * V =
      (titsCoeff K a k * titsCoeff K a l) • Matrix.single (titsRow a k) (titsRow a l) c := by
  have h1 : Matrix.single (titsRow a k) l c =
      titsCoeff K a l • (Matrix.single (titsRow a k) (titsRow a l) c * titsA K a) := by
    rw [single_mul_titsA a (titsRow_injective a hVT), smul_smul, titsCoeff_mul_self, one_smul]
  rw [titsA_mul_single, h1, smul_smul, Matrix.smul_mul, Matrix.mul_assoc, hTV, Matrix.mul_one]

end Tits

/-! ### The permutation of the root positions -/

section Roots

open QuasiSplitUnitary UnitaryArthurMeasure
open SplitBC (Family size)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) (n : ℕ)

local notation "J" => Shimura.KottwitzDual.signedAntidiagonal (size b n) E.Carrier

/-- A unitary type `A` Tits matrix commutes with `j ↦ j' = N - 1 - j` on its rows. -/
theorem titsRow_rev {a : ClassicalTits.Signed (size b n)}
    (hU : ((titsA E.Carrier a).map (conjugation F E))ᵀ * J * titsA E.Carrier a = J)
    (j : Fin (size b n)) : titsRow a (Fin.rev j) = Fin.rev (titsRow a j) := by
  by_contra hne
  have hB : (((titsA E.Carrier a).map (conjugation F E))ᵀ * J) j (titsRow a (Fin.rev j)) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, titsA_apply,
      Shimura.KottwitzDual.signedAntidiagonal]
    split_ifs with h1 h2 <;> simp_all
  have h := congrFun (congrFun hU j) (Fin.rev j)
  rw [mul_titsA_apply, hB, zero_mul] at h
  simp only [Shimura.KottwitzDual.signedAntidiagonal, ite_true] at h
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h.symm

/-- The position in `roots` of the root space at `(r k, r l)`: `(r k, r l)` itself if
`r k + r l + 1 ≤ N`, and otherwise the position `((r l)', (r k)')` of the same root space. -/
def posPair (r : Fin (size b n) → Fin (size b n)) (q : Fin (size b n) × Fin (size b n)) :
    Fin (size b n) × Fin (size b n) :=
  if (r q.1).val + (r q.2).val + 1 ≤ size b n then (r q.1, r q.2)
  else (Fin.rev (r q.2), Fin.rev (r q.1))

variable {b n} {r : Fin (size b n) → Fin (size b n)}

theorem add_add_one_eq_iff (i j : Fin (size b n)) :
    i.val + j.val + 1 = size b n ↔ j = Fin.rev i := by
  rw [Fin.ext_iff, Fin.val_rev]
  omega

theorem posPair_mem (hr : Function.Injective r) {q : Fin (size b n) × Fin (size b n)}
    (hq : q ∈ roots b n) : posPair b n r q ∈ roots b n := by
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  have h1 := (r q.1).isLt
  have h2 := (r q.2).isLt
  unfold posPair
  split_ifs with h
  · exact ⟨fun he => hq.1 (hr he), h⟩
  · refine ⟨fun he => hq.1 (hr (Fin.rev_injective he).symm), ?_⟩
    simp only [Fin.val_rev]
    omega

theorem posPair_antidiag (hr : Function.Injective r) (hrev : ∀ j, r (Fin.rev j) = Fin.rev (r j))
    (q : Fin (size b n) × Fin (size b n)) :
    (posPair b n r q).1.val + (posPair b n r q).2.val + 1 = size b n ↔
      q.1.val + q.2.val + 1 = size b n := by
  rw [add_add_one_eq_iff, add_add_one_eq_iff]
  unfold posPair
  split_ifs
  · dsimp only
    rw [← hrev, hr.eq_iff]
  · dsimp only
    rw [Fin.rev_rev, ← hrev, hr.eq_iff, eq_comm]

theorem posPair_mixed (hr : Function.Injective r) (hrev : ∀ j, r (Fin.rev j) = Fin.rev (r j))
    {k l k' l' : Fin (size b n)} (hq : (k, l) ∈ roots b n) (hq' : (k', l') ∈ roots b n)
    (h2 : ¬ (r k').val + (r l').val + 1 ≤ size b n)
    (he : (r k, r l) = (Fin.rev (r l'), Fin.rev (r k'))) : False := by
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
  obtain ⟨e1, e2⟩ := Prod.mk.inj he
  rw [← hrev] at e1 e2
  have hk := hr e1
  have hl := hr e2
  subst hk hl
  simp only [Fin.val_rev] at hq
  have hl' : l' = Fin.rev k' := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  have := congrArg Fin.val (hrev k')
  rw [← hl', Fin.val_rev] at this
  have := (r k').isLt
  omega

theorem posPair_injOn (hr : Function.Injective r) (hrev : ∀ j, r (Fin.rev j) = Fin.rev (r j))
    {q q' : Fin (size b n) × Fin (size b n)} (hq : q ∈ roots b n) (hq' : q' ∈ roots b n)
    (he : posPair b n r q = posPair b n r q') : q = q' := by
  obtain ⟨k, l⟩ := q
  obtain ⟨k', l'⟩ := q'
  unfold posPair at he
  dsimp only at he
  split_ifs at he with h1 h2 h2
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [hr e1, hr e2]
  · exact (posPair_mixed hr hrev hq hq' h2 he).elim
  · exact (posPair_mixed hr hrev hq' hq h1 he.symm).elim
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [hr (Fin.rev_injective e1), hr (Fin.rev_injective e2)]

/-- The permutation of `roots` induced by a permutation `r` of the coordinates that is
compatible with `j ↦ j'`. -/
def rootPerm (hr : Function.Injective r) (hrev : ∀ j, r (Fin.rev j) = Fin.rev (r j)) :
    roots b n ≃ roots b n :=
  Equiv.ofBijective (fun q => ⟨posPair b n r q.val, posPair_mem hr q.property⟩)
    (Finite.injective_iff_bijective.mp fun q q' h =>
      Subtype.ext (posPair_injOn hr hrev q.2 q'.2 (congrArg Subtype.val h)))

theorem rootPerm_apply (hr : Function.Injective r) (hrev : ∀ j, r (Fin.rev j) = Fin.rev (r j))
    (q : roots b n) : (rootPerm hr hrev q).val = posPair b n r q.val := rfl

variable (b n)

theorem sign_conj {ε : E.Carrier} (hε : ∃ m : ℕ, ε = (-1) ^ m) : conjugation F E ε = ε := by
  obtain ⟨m, rfl⟩ := hε
  simp

theorem flip_coeff (K : ℕ) (e : Bool) : ∃ m : ℕ,
    -((-1 : E.Carrier) ^ K * conjugation F E (if e then traceZero F E else 1)) =
      (-1) ^ m * (if e then traceZero F E else 1) := by
  cases e
  · exact ⟨K + 1, by simp [pow_succ]⟩
  · exact ⟨K, by simp [(traceZero_spec F E).2]⟩

/-- Conjugation by a unitary type `A` Tits matrix carries each root vector to `±` the root
vector of the permuted root position. -/
theorem conj_rootVector {a : ClassicalTits.Signed (size b n)}
    {V : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier}
    (hTV : titsA E.Carrier a * V = 1) (hVT : V * titsA E.Carrier a = 1)
    (hUT : ((titsA E.Carrier a).map (conjugation F E))ᵀ * J * titsA E.Carrier a = J)
    (hUV : (V.map (conjugation F E))ᵀ * J * V = J)
    (q : Fin (size b n) × Fin (size b n)) (e : Bool) :
    ∃ m : ℕ, titsA E.Carrier a * rootVector F E b n q e * V =
      (-1 : E.Carrier) ^ m • rootVector F E b n (posPair b n (titsRow a) q) e := by
  have hr := titsRow_injective a hVT
  have hrev := titsRow_rev F E b n hUT
  have hA := posPair_antidiag hr hrev q
  have hs : titsCoeff E.Carrier a q.1 * titsCoeff E.Carrier a q.2 =
      (-1) ^ (ClassicalTits.crossings a q.1 + ClassicalTits.crossings a q.2) := by
    rw [titsCoeff_eq, titsCoeff_eq, pow_add]
  have h1 : titsA E.Carrier a * rootVector F E b n q e * V =
      (if q.1.val + q.2.val + 1 = size b n then (2 : E.Carrier)⁻¹ else 1) •
        ((-1 : E.Carrier) ^ (ClassicalTits.crossings a q.1 + ClassicalTits.crossings a q.2) •
          skew F E b n (Matrix.single (titsRow a q.1) (titsRow a q.2)
            (if e then traceZero F E else 1))) := by
    rw [rootVector, Matrix.mul_smul, Matrix.smul_mul, skew_conj F E b n hTV hVT hUT hUV,
      titsA_conj_single a hTV hVT, hs, skew_smul F E b n (sign_conj F E ⟨_, rfl⟩)]
  have h2 : rootVector F E b n (posPair b n (titsRow a) q) e =
      (if q.1.val + q.2.val + 1 = size b n then (2 : E.Carrier)⁻¹ else 1) •
        skew F E b n (Matrix.single (posPair b n (titsRow a) q).1 (posPair b n (titsRow a) q).2
          (if e then traceZero F E else 1)) := by
    rw [rootVector]
    simp only [hA]
  rw [h1, h2, smul_comm]
  by_cases hd : (titsRow a q.1).val + (titsRow a q.2).val + 1 ≤ size b n
  · rw [posPair, ite_eq_left hd]
    exact ⟨_, rfl⟩
  · rw [posPair, ite_eq_right hd]
    dsimp only
    obtain ⟨m, hm⟩ := flip_coeff F E ((titsRow a q.1).val + (titsRow a q.2).val) e
    refine ⟨ClassicalTits.crossings a q.1 + ClassicalTits.crossings a q.2 + m, ?_⟩
    rw [skew_flip F E b n (titsRow a q.1), hm, ← smul_eq_mul ((-1 : E.Carrier) ^ m),
      ← Matrix.smul_single, skew_smul F E b n (sign_conj F E ⟨_, rfl⟩),
      smul_comm _ ((-1 : E.Carrier) ^ m), smul_smul, ← pow_add]

end Roots

/-! ### Conjugation, root groups and the coset map -/

section Conjugation

open ArthurMeasure

variable {L : Type*} [Field L] {D : ℕ} {G : Subgroup (GeneralLinear D L)}

/-- The matrix of an element of `G`. -/
abbrev mat (g : G) : Matrix (Fin D) (Fin D) L :=
  ((g : GeneralLinear D L) : Matrix (Fin D) (Fin D) L)

theorem mat_mul (g h : G) : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat (1 : G) = 1 := rfl

theorem mat_inv_mul (g : G) : mat g⁻¹ * mat g = 1 :=
  (g : GeneralLinear D L).inv_mul

theorem mat_mul_inv (g : G) : mat g * mat g⁻¹ = 1 :=
  (g : GeneralLinear D L).mul_inv

theorem mat_injective : Function.Injective (mat : G → Matrix (Fin D) (Fin D) L) :=
  fun _ _ e => Subtype.ext (Units.ext e)

theorem matrixIn_conj (x : G) {H H' : Subgroup G} (hH : ∀ g : G, g ∈ H ↔ x * g * x⁻¹ ∈ H')
    (A : Matrix (Fin D) (Fin D) L) : MatrixIn H A ↔ MatrixIn H' (mat x * A * mat x⁻¹) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨x * g * x⁻¹, (hH g).mp hg, rfl⟩
  · rintro ⟨g', hg', he⟩
    refine ⟨x⁻¹ * g' * x, (hH _).mpr (by simpa [mul_assoc] using hg'), ?_⟩
    change mat x⁻¹ * mat g' * mat x = A
    change mat g' = mat x * A * mat x⁻¹ at he
    calc mat x⁻¹ * mat g' * mat x = mat x⁻¹ * (mat x * A * mat x⁻¹) * mat x := by rw [he]
      _ = (mat x⁻¹ * mat x) * A * (mat x⁻¹ * mat x) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [mat_inv_mul, Matrix.one_mul, Matrix.mul_one]

theorem pow_conj {T V A : Matrix (Fin D) (Fin D) L} (hTV : T * V = 1) (hVT : V * T = 1) (k : ℕ) :
    (T * A * V) ^ k = T * A ^ k * V := by
  induction k with
  | zero => simp [hTV]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc T * A ^ k * V * (T * A * V) = T * A ^ k * (V * T) * A * V := by
          simp only [Matrix.mul_assoc]
      _ = T * (A ^ k * A) * V := by rw [hVT, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem expMat_conj {T V : Matrix (Fin D) (Fin D) L} (hTV : T * V = 1) (hVT : V * T = 1)
    (A : Matrix (Fin D) (Fin D) L) : expMat (T * A * V) = T * expMat A * V := by
  simp only [expMat, pow_conj hTV hVT, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

theorem neg_one_pow_mul_self {R : Type*} [Ring R] (m : ℕ) : ((-1 : R) ^ m) * (-1) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

variable {F : Type*} [Field F] [Algebra F L]

/-- If conjugation by `x` carries `H` onto `H'` and the root vector `X i` to `±X j`, then
the one-parameter subgroup of `X i` lies in `H` if and only if that of `X j` lies in `H'`. -/
theorem forall_matrixIn_iff (x : G) {H H' : Subgroup G}
    (hH : ∀ g : G, g ∈ H ↔ x * g * x⁻¹ ∈ H') {X Y : Matrix (Fin D) (Fin D) L} {m : ℕ}
    (hXY : mat x * X * mat x⁻¹ = ((-1 : F) ^ m) • Y) :
    (∀ t : F, MatrixIn H (expMat (t • X))) ↔ ∀ t : F, MatrixIn H' (expMat (t • Y)) := by
  have key : ∀ t : F, MatrixIn H (expMat (t • X)) ↔
      MatrixIn H' (expMat ((t * (-1) ^ m) • Y)) := by
    intro t
    rw [matrixIn_conj x hH, ← expMat_conj (mat_mul_inv x) (mat_inv_mul x), Matrix.mul_smul,
      Matrix.smul_mul, hXY, smul_smul]
  constructor
  · intro h t
    have := (key (t * (-1) ^ m)).mp (h _)
    rwa [mul_assoc, neg_one_pow_mul_self, mul_one] at this
  · intro h t
    exact (key t).mpr (h _)

open scoped Classical in
/-- Conjugation carries moving roots to moving roots. -/
theorem mem_movingRoots_iff (x : G) {ι : Type*} [Fintype ι] {X : ι → Matrix (Fin D) (Fin D) L}
    (e : ι ≃ ι) (hX : ∀ i, ∃ m : ℕ, mat x * X i * mat x⁻¹ = ((-1 : F) ^ m) • X (e i))
    {N N' R R' : Subgroup G} (hN : ∀ g : G, g ∈ N ↔ x * g * x⁻¹ ∈ R)
    (hN' : ∀ g : G, g ∈ N' ↔ x * g * x⁻¹ ∈ R') (i : ι) :
    i ∈ movingRoots F X N N' ↔ e i ∈ movingRoots F X R R' := by
  obtain ⟨m, hm⟩ := hX i
  simp only [movingRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [forall_matrixIn_iff x hN' hm, forall_matrixIn_iff x hN hm]

theorem cosetOf_eq {N N' : Subgroup G} (y : N') {A : Matrix (Fin D) (Fin D) L}
    (hy : mat (y : G) = A) : cosetOf (N := N) (N' := N') A = Quotient.mk _ y := by
  have h : ∃ z : N', mat (z : G) = A := ⟨y, hy⟩
  rw [cosetOf, dite_eq_left h]
  congr 1
  exact Subtype.ext (mat_injective ((Classical.choose_spec h).trans hy.symm))

theorem cosetOf_of_not {N N' : Subgroup G} {A : Matrix (Fin D) (Fin D) L}
    (h : ¬ ∃ z : N', mat (z : G) = A) : cosetOf (N := N) (N' := N') A = Quotient.mk _ 1 := by
  rw [cosetOf, dite_eq_right h]

end Conjugation

/-! ### Measurability of the coset map -/

section Measurability

open ArthurMeasure _root_.Topology

variable {L : Type*} [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] {D : ℕ}
  {G : Subgroup (GeneralLinear D L)}

/-- If `G` is closed in `GL_D(L)` and inversion on `G` is the restriction of a continuous map
of matrices, then the matrices of a closed subgroup of `G` form a closed embedding. -/
theorem isClosedEmbedding_mat (hG : IsClosed (G : Set (GeneralLinear D L))) {N' : Subgroup G}
    (hN' : IsClosed (N' : Set G))
    (inv' : Matrix (Fin D) (Fin D) L → Matrix (Fin D) (Fin D) L) (hinv' : Continuous inv')
    (hinv : ∀ g : G, mat g⁻¹ = inv' (mat g)) :
    IsClosedEmbedding (fun y : N' => mat (y : G)) := by
  have hk : IsClosedEmbedding (fun y : N' => ((y : G) : GeneralLinear D L)) :=
    hG.isClosedEmbedding_subtypeVal.comp hN'.isClosedEmbedding_subtypeVal
  have hE := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin D) (Fin D) L)).comp hk
  let pairOf : Matrix (Fin D) (Fin D) L → Matrix (Fin D) (Fin D) L × (Matrix (Fin D) (Fin D) L)ᵐᵒᵖ :=
    fun A => (A, MulOpposite.op (inv' A))
  have hpair : Continuous pairOf := continuous_id.prodMk (MulOpposite.continuous_op.comp hinv')
  have hcomp : pairOf ∘ (fun y : N' => mat (y : G)) =
      Units.embedProduct _ ∘ fun y : N' => ((y : G) : GeneralLinear D L) := by
    funext y
    simp only [Function.comp, pairOf, Units.embedProduct_apply]
    rw [← hinv]
    rfl
  have hιc : Continuous (fun y : N' => mat (y : G)) := Units.continuous_val.comp hk.continuous
  refine ⟨IsEmbedding.of_comp hιc hpair (by rw [hcomp]; exact hE.isEmbedding), ?_⟩
  have hrange : Set.range (fun y : N' => mat (y : G)) = pairOf ⁻¹'
      Set.range (Units.embedProduct _ ∘ fun y : N' => ((y : G) : GeneralLinear D L)) := by
    ext A
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (congrFun hcomp y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Prod.fst ((congrFun hcomp y).trans hy)⟩
  rw [hrange]
  exact hE.isClosed_range.preimage hpair

/-- The coset map `A ↦ (N ∩ N') y` (for `y ∈ N'` with matrix `A`, and the trivial coset if
there is none) is Borel measurable. -/
theorem measurable_cosetOf [MeasurableSpace (Matrix (Fin D) (Fin D) L)]
    [BorelSpace (Matrix (Fin D) (Fin D) L)] (hG : IsClosed (G : Set (GeneralLinear D L)))
    {N N' : Subgroup G} [MeasurableSpace (WeylQuotient N N' 1)]
    [BorelSpace (WeylQuotient N N' 1)] (hN' : IsClosed (N' : Set G))
    (inv' : Matrix (Fin D) (Fin D) L → Matrix (Fin D) (Fin D) L) (hinv' : Continuous inv')
    (hinv : ∀ g : G, mat g⁻¹ = inv' (mat g)) :
    Measurable (fun A => cosetOf (N := N) (N' := N') A) := by
  let _ : MeasurableSpace N' := borel _
  have _ : BorelSpace N' := ⟨rfl⟩
  have hemb := isClosedEmbedding_mat hG hN' inv' hinv' hinv
  have heq : (fun A => cosetOf (N := N) (N' := N') A) =
      Function.extend (fun y : N' => mat (y : G)) (Quotient.mk _) (fun _ => Quotient.mk _ 1) := by
    funext A
    by_cases h : ∃ z : N', mat (z : G) = A
    · obtain ⟨y, rfl⟩ := h
      rw [cosetOf_eq y rfl, hemb.injective.extend_apply]
    · rw [cosetOf_of_not h, Function.extend_apply' _ _ _ h]
  have hmk : Measurable (fun y : N' => (Quotient.mk _ y : WeylQuotient N N' 1)) :=
    Continuous.measurable (γ := WeylQuotient N N' 1) continuous_quot_mk
  rw [heq]
  exact hemb.measurableEmbedding.measurable_extend hmk measurable_const

omit [T2Space L] in
theorem continuous_expMat : Continuous (expMat : Matrix (Fin D) (Fin D) L → _) := by
  unfold expMat
  exact continuous_finsetSum _ fun k _ => by fun_prop

/-- The map `t ↦ (N ∩ N') exp (∑ t_q X_q)` of `arthurMeasure` is measurable. -/
theorem measurable_arthurCoset {F : Type*} [Field F] [Algebra F L] [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    (halg : Continuous (algebraMap F L)) [MeasurableSpace (Matrix (Fin D) (Fin D) L)]
    [BorelSpace (Matrix (Fin D) (Fin D) L)] (hG : IsClosed (G : Set (GeneralLinear D L)))
    {N N' : Subgroup G} [MeasurableSpace (WeylQuotient N N' 1)]
    [BorelSpace (WeylQuotient N N' 1)] (hN' : IsClosed (N' : Set G))
    (inv' : Matrix (Fin D) (Fin D) L → Matrix (Fin D) (Fin D) L) (hinv' : Continuous inv')
    (hinv : ∀ g : G, mat g⁻¹ = inv' (mat g)) {ι : Type*} [Fintype ι]
    (X : ι → Matrix (Fin D) (Fin D) L) (s : Finset ι) :
    Measurable (fun t : s → F => cosetOf (N := N) (N' := N') (expMat (∑ q, t q • X q))) := by
  refine (measurable_cosetOf hG hN' inv' hinv' hinv).comp (Continuous.measurable ?_)
  refine continuous_expMat.comp (continuous_finsetSum _ fun q _ => ?_)
  have h : (fun t : s → F => t q • X q) = fun t => algebraMap F L (t q) • X q :=
    funext fun t => (algebraMap_smul L (t q) (X q)).symm
  rw [h]
  exact ((halg.comp (continuous_apply q)).smul continuous_const)

end Measurability

/-! ### The unitary group -/

section Unitary

open QuasiSplitUnitary UnitaryArthurMeasure ArthurMeasure
open SplitBC (Family size)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) (n : ℕ)

local notation "J" => Shimura.KottwitzDual.signedAntidiagonal (size b n) E.Carrier

omit [Algebra.IsQuadraticExtension F.Carrier E.Carrier] in
theorem continuous_algebraMap_carrier [IsScalarTower (Padic p) F.Carrier E.Carrier] :
    Continuous (algebraMap F.Carrier E.Carrier) :=
  IsModuleTopology.continuous_of_linearMap
    ((Algebra.linearMap F.Carrier E.Carrier).restrictScalars (Padic p))

/-- The inverse of an element of the unitary group is `J⁻¹ σ(g)ᵀ J`. -/
theorem mat_inv_eq (g : points F E b n) :
    mat g⁻¹ = Jᵀ * ((mat g).map (conjugation F E))ᵀ * J := by
  have hJ2 : Jᵀ * J = 1 := Shimura.KottwitzDual.signedAntidiagonal_transpose_mul _ _
  have h : ((mat g).map (conjugation F E))ᵀ * J * mat g = J := unitary_relation F E b n g
  calc mat g⁻¹ = (Jᵀ * J) * mat g⁻¹ := by rw [hJ2, Matrix.one_mul]
    _ = Jᵀ * ((((mat g).map (conjugation F E))ᵀ * J * mat g) * mat g⁻¹) := by
        rw [h, Matrix.mul_assoc]
    _ = Jᵀ * ((mat g).map (conjugation F E))ᵀ * J * (mat g * mat g⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mat_mul_inv, Matrix.mul_one]

theorem continuous_unitaryInv [IsScalarTower (Padic p) F.Carrier E.Carrier] :
    Continuous fun A : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier =>
      Jᵀ * (A.map (conjugation F E))ᵀ * J :=
  (continuous_const.matrix_mul
    ((continuous_id.matrix_map (continuous_conjugation F E)).matrix_transpose)).matrix_mul
      continuous_const

/-- Conjugation by `x` carries the coset map of `(N, N')` to that of `(R, R')`. -/
theorem cosetOf_conj [IsScalarTower (Padic p) F.Carrier E.Carrier] (x : points F E b n)
    {N N' R R' : Subgroup (points F E b n)}
    (hU : ∀ u, u ∈ movedRadical N 1 ↔ Continuous.innerConjugationEquiv x u ∈ movedRadical R 1)
    (hN' : ∀ g, g ∈ N' ↔ Continuous.innerConjugationEquiv x g ∈ R')
    (A : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier) :
    Plancherel.StandardIntertwining.ambientEquivQuotient (Continuous.innerConjugationEquiv x) hU hN'
        (cosetOf (N := N) (N' := N') A) = cosetOf (N := R) (N' := R') (mat x * A * mat x⁻¹) := by
  by_cases h : ∃ z : N', mat (z : points F E b n) = A
  · obtain ⟨y, rfl⟩ := h
    rw [cosetOf_eq y rfl, Plancherel.StandardIntertwining.ambientEquivQuotient_mk]
    exact (cosetOf_eq _ rfl).symm
  · rw [cosetOf_of_not h, Plancherel.StandardIntertwining.ambientEquivQuotient_mk, map_one,
      cosetOf_of_not]
    rintro ⟨z, hz⟩
    apply h
    refine ⟨⟨x⁻¹ * z * x, (hN' _).mpr (by simp [mul_assoc])⟩, ?_⟩
    change mat x⁻¹ * mat (z : points F E b n) * mat x = A
    rw [hz]
    calc mat x⁻¹ * (mat x * A * mat x⁻¹) * mat x = (mat x⁻¹ * mat x) * A * (mat x⁻¹ * mat x) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [mat_inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by an element of the unitary group whose matrix is a type `A` Tits matrix
permutes the root vectors up to sign, preserving the factors. -/
theorem conj_rootVectors (x : points F E b n) {a : ClassicalTits.Signed (size b n)}
    (hx : mat x = titsA E.Carrier a) :
    ∃ e : roots b n × Bool ≃ roots b n × Bool, (∀ i, factors F E b n (e i) = factors F E b n i) ∧
      ∀ i, ∃ m : ℕ, mat x * rootVectors F E b n i * mat x⁻¹ =
        ((-1 : F.Carrier) ^ m) • rootVectors F E b n (e i) := by
  have hTV : titsA E.Carrier a * mat x⁻¹ = 1 := by rw [← hx]; exact mat_mul_inv x
  have hVT : mat x⁻¹ * titsA E.Carrier a = 1 := by rw [← hx]; exact mat_inv_mul x
  have hUT : ((titsA E.Carrier a).map (conjugation F E))ᵀ * J * titsA E.Carrier a = J := by
    rw [← hx]; exact unitary_relation F E b n x
  have hUV : ((mat x⁻¹).map (conjugation F E))ᵀ * J * mat x⁻¹ = J := unitary_relation F E b n x⁻¹
  have hr := titsRow_injective a hVT
  have hrev := titsRow_rev F E b n hUT
  refine ⟨(rootPerm hr hrev).prodCongr (Equiv.refl Bool), fun i => ?_, fun i => ?_⟩
  · obtain ⟨q, e⟩ := i
    simp only [factors, factor, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      rootPerm_apply, posPair_antidiag hr hrev]
  · obtain ⟨m, hm⟩ := conj_rootVector F E b n hTV hVT hUT hUV i.1.val i.2
    refine ⟨m, ?_⟩
    rw [hx]
    simp only [rootVectors, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
      rootPerm_apply]
    rw [hm, ← algebraMap_smul E.Carrier ((-1 : F.Carrier) ^ m), map_pow, map_neg, map_one]

theorem measurePreserving_mul_neg_one_pow (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    [μ.Regular] (m : ℕ) : MeasurePreserving (fun c : F.Carrier => c * (-1) ^ m) μ μ := by
  rcases neg_one_pow_eq_or F.Carrier m with h | h
  · simp only [h, mul_one]
    exact MeasurePreserving.id μ
  · simp only [h, mul_neg, mul_one]
    exact Measure.measurePreserving_neg μ

end Unitary

end UnitaryArthurMeasureTransport

open UnitaryArthurMeasureTransport UnitaryArthurMeasure ArthurMeasure QuasiSplitUnitary in
/-- Conjugation by a Weyl lift whose matrix is a type `A` Tits matrix carries Arthur's measure
of `(Q, Q')` to that of the conjugate pair `(R, R')`. -/
theorem unitaryArthurMeasureTransport : UnitaryArthurMeasureTransportStatement.{u, v} := by
  intro p _ F E _ _ _ b n ψ μF c d a x hx Q _ Q' _ R R' h h' Φ Φ' hΦ
  let _ : MeasurableSpace (Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) E.Carrier) :=
    borel _
  have _ : BorelSpace (Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) E.Carrier) :=
    ⟨rfl⟩
  let i₁ : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  let i₂ : MeasurableSpace (WeylQuotient R.N R'.N 1) := borel _
  have _ : BorelSpace (WeylQuotient Q.N Q'.N 1) := ⟨rfl⟩
  have _ : BorelSpace (WeylQuotient R.N R'.N 1) := ⟨rfl⟩
  have _ := LocalFieldTopology.secondCountableTopology F.Carrier
  have hx' : mat x.rep = titsA E.Carrier a := hx
  obtain ⟨e, hfac, hX⟩ := conj_rootVectors F E b n x.rep hx'
  have hU : ∀ u, u ∈ movedRadical Q.N 1 ↔
      Continuous.innerConjugationEquiv x.rep u ∈ movedRadical R.N 1 := by
    intro u
    simp only [movedRadical, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      inv_one, one_mul, mul_one, Continuous.innerConjugationEquiv_apply]
    exact h.radical u
  let φ := Plancherel.StandardIntertwining.ambientEquivQuotient
    (Continuous.innerConjugationEquiv x.rep) hU h'.radical
  have hΦφ : ∀ z, Φ z = Φ' (φ z) := by
    intro z
    induction z using Quotient.ind with
    | _ y => exact hΦ y ⟨x.rep * y * x.rep⁻¹, (h'.radical y).mp y.property⟩ rfl
  let X := rootVectors F E b n
  have hmem : ∀ i, i ∈ movingRoots F.Carrier X Q.N Q'.N ↔ e i ∈ movingRoots F.Carrier X R.N R'.N :=
    mem_movingRoots_iff x.rep e hX h.radical h'.radical
  let eQR := e.subtypeEquiv hmem
  let μ := μF.val.measure
  let ε : movingRoots F.Carrier X Q.N Q'.N → F.Carrier := fun q => (-1) ^ (hX q.val).choose
  let Ψ : (movingRoots F.Carrier X Q.N Q'.N → F.Carrier) → (movingRoots F.Carrier X R.N R'.N → F.Carrier) :=
    (MeasurableEquiv.piCongrLeft (fun _ => F.Carrier) eQR) ∘ fun t q => t q * ε q
  have hΨ : MeasurePreserving Ψ (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_piCongrLeft (fun _ => μ) eQR).comp
      (measurePreserving_pi _ _ fun q => measurePreserving_mul_neg_one_pow F μ _)
  have hΨapp : ∀ t q, Ψ t (eQR q) = t q * ε q := fun t q =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => F.Carrier) eQR (fun q => t q * ε q) q
  let fQ := fun t : movingRoots F.Carrier X Q.N Q'.N → F.Carrier =>
    cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))
  let fR := fun t : movingRoots F.Carrier X R.N R'.N → F.Carrier =>
    cosetOf (N := R.N) (N' := R'.N) (expMat (∑ q, t q • X q))
  have hfQ : Measurable fQ :=
    measurable_arthurCoset (continuous_algebraMap_carrier F E) (isClosed_points F E b n)
      Q'.closed _ (continuous_unitaryInv F E b n) (mat_inv_eq F E b n) X _
  have hfR : Measurable fR :=
    measurable_arthurCoset (continuous_algebraMap_carrier F E) (isClosed_points F E b n)
      R'.closed _ (continuous_unitaryInv F E b n) (mat_inv_eq F E b n) X _
  have hcomm : φ ∘ fQ = fR ∘ Ψ := by
    funext t
    show φ (cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) =
      cosetOf (N := R.N) (N' := R'.N) (expMat (∑ q, Ψ t q • X q))
    rw [cosetOf_conj F E b n x.rep hU h'.radical,
      ← expMat_conj (mat_mul_inv x.rep) (mat_inv_mul x.rep)]
    congr 2
    rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp eQR]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hΨapp, Matrix.mul_smul, Matrix.smul_mul, (hX q.val).choose_spec, smul_smul]
    rfl
  have hmap : Measure.map φ (unitaryArthurMeasure F E b n μF Q Q') =
      unitaryArthurMeasure F E b n μF R R' := by
    show Measure.map φ ((∏ q ∈ movingRoots F.Carrier X Q.N Q'.N, factors F E b n q) •
        Measure.map fQ (Measure.pi fun _ => μ)) =
      (∏ q ∈ movingRoots F.Carrier X R.N R'.N, factors F E b n q) •
        Measure.map fR (Measure.pi fun _ => μ)
    rw [Measure.map_smul, Measure.map_map φ.continuous.measurable hfQ, hcomm,
      ← Measure.map_map hfR hΨ.measurable, hΨ.map_eq,
      Finset.prod_equiv e hmem fun i _ => (hfac i).symm]
    exact φ.continuous.measurable.aemeasurable
  calc ∫⁻ z, Φ z ∂(unitaryArthurMeasure F E b n μF Q Q')
      = ∫⁻ z, Φ' (φ z) ∂(unitaryArthurMeasure F E b n μF Q Q') :=
        lintegral_congr fun z => hΦφ z
    _ = ∫⁻ w, Φ' w ∂(Measure.map φ.toMeasurableEquiv (unitaryArthurMeasure F E b n μF Q Q')) :=
        (lintegral_map_equiv Φ' φ.toMeasurableEquiv).symm
    _ = ∫⁻ w, Φ' w ∂(unitaryArthurMeasure F E b n μF R R') := by
        rw [← hmap]
        rfl

end Langlands.Endoscopy.GenericIntertwining
