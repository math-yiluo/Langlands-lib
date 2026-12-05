import Langlands.Representation.GLHighestWeight.Coordinates
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Irreducibility in coordinates

Over a field `L` of characteristic zero the matrices `hwLie e Z` act irreducibly on `L^d`
(`hwLie_irreducible`): this is the irreducibility of the Lie span (`lieSpan_irreducible`) read in
the basis `basisPoly e`. The matrices `hwEval e g` for families `g` of invertible matrices over
`L` also act irreducibly (`hwEval_irreducible`): a subspace stable under the elementary matrices
`1 + s E^{(i)}_{ab}` for all `s ≠ -1` is stable under the coefficient of `s` of the polynomial
`s ↦ hwEval e (1 + s E^{(i)}_{ab})`, which is `hwLie e E^{(i)}_{ab}`.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ)

section Lie

variable (L : Type*) [Field L] [CharZero L]

/-- Coordinates to polynomials: `w ↦ Σ_j w_j basisPoly_j`. -/
def toPoly : (Fin (hwDim e) → L) →ₗ[L] MvPolynomial (Var I n) L where
  toFun w := ∑ j, w j • basisPolyS e L j
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem toPoly_injective : Function.Injective (toPoly e L) := fun w w' h =>
  eq_of_sum_eq e w w' h

theorem range_toPoly : LinearMap.range (toPoly e L) = lieSpan L e := by
  rw [← span_basisPoly_eq_lieSpan]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    show ∑ j, w j • basisPolyS e L j ∈ _
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range.mpr ⟨Pi.single j 1, by simp [toPoly, Pi.single_apply]⟩

theorem der_toPoly (Z : I → Matrix (Fin n) (Fin n) L) (w : Fin (hwDim e) → L) :
    der Z (toPoly e L w) = toPoly e L (hwLie e Z *ᵥ w) := by
  simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul,
    der_basisPolyS, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **Irreducibility of the Lie algebra action** in coordinates. -/
theorem hwLie_irreducible (M : Submodule L (Fin (hwDim e) → L))
    (hM : ∀ (Z : I → Matrix (Fin n) (Fin n) L), ∀ w ∈ M, hwLie e Z *ᵥ w ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  have hle : M.map (toPoly e L) ≤ lieSpan L e := by
    rw [← range_toPoly]
    exact LinearMap.map_le_range
  have hstab : IsDerStable L (M.map (toPoly e L)) := by
    rintro Z _ ⟨w, hw, rfl⟩
    rw [der_toPoly]
    exact ⟨_, hM Z w hw, rfl⟩
  rcases lieSpan_irreducible e L hle hstab with h | h
  · left
    apply Submodule.map_injective_of_injective (toPoly_injective e L)
    rw [h, Submodule.map_bot]
  · right
    apply Submodule.map_injective_of_injective (toPoly_injective e L)
    rw [h, Submodule.map_top, range_toPoly]

end Lie

section Group

variable {L : Type*} [Field L] [CharZero L]

theorem hwLie_unit {S : Type*} [CommRing S] [Algebra ℚ S] (i : I) (a b : Fin n) :
    hwLie e (unit i a b : I → Matrix (Fin n) (Fin n) S) =
      (hwLieQ e (i, a, b)).map (algebraMap ℚ S) := by
  rw [hwLie, Finset.sum_eq_single (i, a, b)]
  · simp [unit]
  · rintro ⟨i', a', b'⟩ _ h
    by_cases hi : i' = i
    · subst hi
      have : ¬ (a = a' ∧ b = b') := fun h' => h (by rw [h'.1, h'.2])
      simp [unit, this]
    · simp [unit, hi]
  · simp

theorem hwLie_eq_sum {S : Type*} [CommRing S] [Algebra ℚ S] (Z : I → Matrix (Fin n) (Fin n) S) :
    hwLie e Z = ∑ v : Var I n, Z v.1 v.2.1 v.2.2 • hwLie e (unit v.1 v.2.1 v.2.2) := by
  simp only [hwLie_unit]
  rfl

omit [CharZero L] in
private theorem snd_aeval_eps (P : Polynomial L) :
    TrivSqZeroExt.snd (Polynomial.aeval (DualNumber.eps : DualNumber L) P) = P.coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    rcases k with _ | _ | k
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · have : (DualNumber.eps : DualNumber L) ^ (k + 2) = 0 := by
        rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      simp [this]

omit [Fintype I] [CharZero L] in
private theorem isUnit_one_add_unit (i : I) (a b : Fin n) (s : L) (hs : s ≠ -1) (j : I) :
    IsUnit ((1 + s • unit i a b : I → Matrix (Fin n) (Fin n) L) j) := by
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, unit, Pi.single_eq_same]
    by_cases hab : a = b
    · subst hab
      have h1 : (1 + s) ≠ 0 := fun h => hs (by linear_combination h)
      refine ⟨⟨1 + s • Matrix.single a a 1, 1 + (-s / (1 + s)) • Matrix.single a a 1, ?_, ?_⟩,
        rfl⟩
      · rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm,
          Matrix.single_mul_single_same, mul_one, add_assoc, ← add_smul, ← add_smul]
        rw [show s + (-s / (1 + s) + s * (-s / (1 + s))) = 0 by field_simp; ring, zero_smul,
          add_zero]
      · rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm,
          Matrix.single_mul_single_same, mul_one, add_assoc, ← add_smul, ← add_smul]
        rw [show -s / (1 + s) + (s + -s / (1 + s) * s) = 0 by field_simp; ring, zero_smul,
          add_zero]
    · refine ⟨⟨1 + s • Matrix.single a b 1, 1 - s • Matrix.single a b 1, ?_, ?_⟩, rfl⟩
      · rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm,
          Matrix.single_mul_single_of_ne (h := Ne.symm hab), smul_zero]
        abel
      · rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm,
          Matrix.single_mul_single_of_ne (h := Ne.symm hab), smul_zero]
        abel
  · simp [unit, hj]

omit [Fintype I] in
private theorem map_one_add_smul_unit {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (x : R) (i : I) (a b : Fin n) :
    (fun j => ((1 + x • (unit i a b : I → Matrix (Fin n) (Fin n) R)) j).map φ) =
      1 + φ x • (unit i a b : I → Matrix (Fin n) (Fin n) T) := by
  funext j
  ext r c
  by_cases hj : j = i
  · subst hj
    simp only [Matrix.map_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, unit,
      Pi.single_eq_same, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, unit,
      Pi.single_eq_of_ne hj, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private theorem fst_algebraMap_rat (q : ℚ) :
    TrivSqZeroExt.fst (algebraMap ℚ (DualNumber L) q) = algebraMap ℚ L q := by
  have := RingHom.ext_rat ((TrivSqZeroExt.fstHom L L L).toRingHom.comp
    (algebraMap ℚ (DualNumber L))) (algebraMap ℚ L)
  exact congrArg (fun f : ℚ →+* L => f q) this

theorem hwLieQ_mulVec_mem (M : Submodule L (Fin (hwDim e) → L))
    (hM : ∀ g : I → Matrix (Fin n) (Fin n) L, (∀ i, IsUnit (g i)) →
      ∀ w ∈ M, hwEval e g *ᵥ w ∈ M) (i : I) (a b : Fin n) {w : Fin (hwDim e) → L}
    (hw : w ∈ M) : hwLie e (unit i a b : I → Matrix (Fin n) (Fin n) L) *ᵥ w ∈ M := by
  classical
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  rw [hwLie_unit]
  set h := (hwLieQ e (i, a, b)).map (algebraMap ℚ L)
  set Φ := hwEval e (1 + (Polynomial.X : Polynomial L) •
    (unit i a b : I → Matrix (Fin n) (Fin n) (Polynomial L))) with hΦ
  have heval : ∀ s : L, Φ.map (Polynomial.evalRingHom s) = hwEval e (1 + s • unit i a b) := by
    intro s
    have := hwEval_map e (Polynomial.evalRingHom s) (1 + (Polynomial.X : Polynomial L) •
      (unit i a b : I → Matrix (Fin n) (Fin n) (Polynomial L)))
    rw [map_one_add_smul_unit, Polynomial.coe_evalRingHom, Polynomial.eval_X] at this
    exact this.symm
  have hdual : Φ.map (Polynomial.aeval (DualNumber.eps : DualNumber L)).toRingHom =
      1 + (DualNumber.eps : DualNumber L) • (hwLieQ e (i, a, b)).map (algebraMap ℚ _) := by
    have := hwEval_map e (Polynomial.aeval (DualNumber.eps : DualNumber L)).toRingHom
      (1 + (Polynomial.X : Polynomial L) •
        (unit i a b : I → Matrix (Fin n) (Fin n) (Polynomial L)))
    rw [map_one_add_smul_unit] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at this ⊢
    rw [← this, hwEval_one_add_smul e _ DualNumber.eps_mul_eps, hwLie_unit]
  have hcoeff : ∀ j l, (Φ j l).coeff 1 = h j l := by
    intro j l
    have := congrArg (fun A : Matrix (Fin (hwDim e)) (Fin (hwDim e)) (DualNumber L) =>
      TrivSqZeroExt.snd (A j l)) hdual
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [snd_aeval_eps] at this
    rw [this]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      zero_mul, one_mul, zero_add, Matrix.map_apply, fst_algebraMap_rat, h]
    split_ifs <;> simp
  by_contra hx
  have hq : (M.mkQ (h *ᵥ w)) ≠ 0 := by
    rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero L hq
  let ℓ := f ∘ₗ M.mkQ
  have hℓM : ∀ y ∈ M, ℓ y = 0 := fun y hy => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero M).mpr hy]
  let c : Fin (hwDim e) → L := fun j => ℓ fun j' => if j = j' then 1 else 0
  have hℓ : ∀ y, ℓ y = ∑ j, y j * c j := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ ℓ y]
    rfl
  let q : Polynomial L := ∑ j, ∑ l, Polynomial.C (c j * w l) * Φ j l
  have hroot : ∀ s : L, s ≠ -1 → q.eval s = 0 := by
    intro s hs
    have h1 : q.eval s = ℓ (hwEval e (1 + s • unit i a b) *ᵥ w) := by
      rw [← heval, hℓ]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h1]
    exact hℓM _ (hM _ (isUnit_one_add_unit i a b s hs) w hw)
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : Set.Infinite ({-1}ᶜ : Set L) := (Set.finite_singleton _).infinite_compl
    exact hinf.mono fun s hs => hroot s hs
  have h1 := congrArg (fun P : Polynomial L => P.coeff 1) hq0
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hcoeff,
    Polynomial.coeff_zero] at h1
  apply hf
  change ℓ (h *ᵥ w) = 0
  rw [hℓ, ← h1]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Irreducibility of the group action** in coordinates: over a field of characteristic zero,
a subspace of `L^d` stable under `hwEval e g` for all families `g` of invertible matrices is
`0` or `L^d`. -/
theorem hwEval_irreducible (M : Submodule L (Fin (hwDim e) → L))
    (hM : ∀ g : I → Matrix (Fin n) (Fin n) L, (∀ i, IsUnit (g i)) →
      ∀ w ∈ M, hwEval e g *ᵥ w ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  refine hwLie_irreducible e L M fun Z w hw => ?_
  rw [hwLie_eq_sum, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (hwLieQ_mulVec_mem e M hM v.1 v.2.1 v.2.2 hw)

end Group

end Langlands.Representation.GLHighestWeight
