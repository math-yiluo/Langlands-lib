import Langlands.Endoscopy.Real.RealEllipticDiscriminantStatement
import Langlands.Endoscopy.Real.RealEllipticWeylSumStatement

/-! # Symplectic determinants for the two sign blocks -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticDiscriminant EllipticSum

namespace EllipticConnected

variable {m : ℕ}

/-- Index the orbit families by the strict triangles and diagonal of a square. -/
def square (m : ℕ) : Orbits m ≃ Fin m × Fin m := by
  let f : Orbits m → Fin m × Fin m := Sum.elim (Sum.elim Subtype.val (fun p => p.val.swap))
    (fun i => (i,i))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ((⟨⟨i,j⟩, h⟩ | ⟨⟨i,j⟩, h⟩) | i) ((⟨⟨k,l⟩, g⟩ | ⟨⟨k,l⟩, g⟩) | k) he <;>
      simp [f] at he ⊢ <;> grind
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨.inl (.inl ⟨(i,j),h⟩), rfl⟩
    · exact ⟨.inr i, rfl⟩
    · exact ⟨.inl (.inr ⟨(j,i),h⟩), rfl⟩

/-- Retain exactly the roots whose two indices have equal signs, including the diagonal. -/
abbrev Roots (r : PairSigns m) :=
  {o : Orbits m // r (some (square m o).1) = r (some (square m o).2)}

def values (r : PairSigns m) (a : Points m) (i : Roots r) : ℂ := orbitValue a i.val

def negative (r : PairSigns m) := Fintype.card {i : Fin m // r (some i) ≠ 1}

theorem rank (r : PairSigns m) : positive r + negative r = m := by
  simp only [positive, negative, Fintype.card_subtype, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, Fintype.card_fin]

theorem card_roots (r : PairSigns m) :
    Fintype.card (Roots r) = positive r ^ 2 + negative r ^ 2 := by
  classical
  let p := fun i : Fin m => r (some i) = 1
  let e : Roots r ≃ {x : Fin m × Fin m // p x.1 = p x.2} :=
    (square m).subtypeEquiv fun o => by
      dsimp only [p]
      rcases Int.units_eq_one_or (r (some (square m o).1)) with hi|hi <;>
        rcases Int.units_eq_one_or (r (some (square m o).2)) with hj|hj <;> simp [hi, hj]
  rw [Fintype.card_congr e, Fintype.card_subtype, ← Finset.univ_product_univ,
    Finset.filter_product_card _ _ p p, positive, negative, Fintype.card_subtype,
    Fintype.card_subtype, sq, sq]

def halfDim (n : ℕ) := n * (n + 1) / 2

theorem twice_halfDim (n : ℕ) : 2 * halfDim n = n + n ^ 2 := by
  rw [halfDim, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)]
  ring

def qH (r : PairSigns m) := halfDim (positive r) + halfDim (negative r)

theorem twice_qH (r : PairSigns m) : 2 * qH r = m + Fintype.card (Roots r) := by
  rw [qH, mul_add, twice_halfDim, twice_halfDim, card_roots, add_add_add_comm, rank]

theorem halfDim_add (p q : ℕ) : halfDim (p + q) = p * q + (halfDim p + halfDim q) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_halfDim, mul_add, mul_add 2 (halfDim p), twice_halfDim, twice_halfDim]
  ring

theorem phase_sign (r : PairSigns m) :
    (-1 : ℂ) ^ halfDim m / (-1 : ℂ) ^ qH r = (-1 : ℂ) ^ (positive r * negative r) := by
  have h := halfDim_add (positive r) (negative r)
  rw [rank] at h
  rw [h, pow_add, qH, mul_div_cancel_right₀ _ (by simp)]

theorem regular (r : PairSigns m) {a : Points m} (hr : Function.Injective (eigenvalues a)) :
    denominator (values r a) ≠ 0 := by
  have h := EllipticDenominator.product_ne_zero hr
  rw [← denominator_orbitValue, denominator, Finset.prod_ne_zero_iff] at h
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h i.val (Finset.mem_univ _)

abbrev Axes (m : ℕ) := Fin m ⊕ Fin m
abbrev Mat (m : ℕ) := Matrix (Axes m) (Axes m) ℂ

def block (r : PairSigns m) (i : Axes m) : ℤˣ := r (some (Sum.elim id id i))

def orientation : Axes m → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- Symplectic Lie algebras on the two sign blocks, with the first and second
summands of the axes paired by the standard alternating form. -/
def lie (r : PairSigns m) : Submodule ℂ (Mat m) where
  carrier := {X | (∀ i j, block r i ≠ block r j → X i j = 0) ∧
    ∀ i j, X i j = -(orientation i * orientation j) * X j.swap i.swap}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro i j h
      simp only [Matrix.add_apply, hx i j h, hy i j h, add_zero]
    · intro i j
      rw [Matrix.add_apply, hx' i j, hy' i j, Matrix.add_apply, mul_add]
  smul_mem' := by
    rintro c X ⟨hx, hx'⟩
    constructor
    · intro i j h
      simp only [Matrix.smul_apply, hx i j h, smul_zero]
    · intro i j
      rw [Matrix.smul_apply, hx' i j, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

def torus (r : PairSigns m) : Submodule ℂ (lie r) where
  carrier := {X | ∀ i j, i ≠ j → X.val i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hij
    change X.val i j + Y.val i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' := by
    intro c X hX i j hij
    change c * X.val i j = 0
    rw [hX i j hij, mul_zero]

/-- The A block is strictly lower triangular and the B block is zero.
The other two blocks are C symmetric and minus the transpose of A. -/
def chamber (r : PairSigns m) : Submodule ℂ (lie r) where
  carrier := {X | (∀ i j, i ≤ j → X.val (.inl i) (.inl j) = 0) ∧
    ∀ i j, X.val (.inl i) (.inr j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro i j h
      exact (congrArg₂ (· + ·) (hx i j h) (hy i j h)).trans (add_zero _)
    · intro i j
      exact (congrArg₂ (· + ·) (hx' i j) (hy' i j)).trans (add_zero _)
  smul_mem' := by
    rintro c X ⟨hx, hx'⟩
    constructor
    · intro i j h
      exact (congrArg (c * ·) (hx i j h)).trans (mul_zero _)
    · intro i j
      exact (congrArg (c * ·) (hx' i j)).trans (mul_zero _)

def weight (a : Points m) : Axes m → ℂˣ :=
  Sum.elim (fun i => a (some i)) (fun i => (a (some i))⁻¹)

theorem weight_swap (a : Points m) (i : Axes m) : weight a i.swap = (weight a i)⁻¹ := by
  cases i <;> simp [weight]

/-- Conjugation by the diagonal element of the symplectic torus. -/
def conjugation (a : Points m) : Module.End ℂ (Mat m) where
  toFun X := Matrix.of fun i j => (weight a i / weight a j).val * X i j
  map_add' X Y := by ext; simp [mul_add]
  map_smul' c X := by ext; simp [mul_left_comm]

theorem conjugation_apply (a : Points m) (X : Mat m) :
    conjugation a X = Matrix.diagonal (fun i => (weight a i).val) * X *
      Matrix.diagonal (fun i => ((weight a i)⁻¹).val) := by
  ext i j
  simp [conjugation, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv, mul_right_comm]

def adjoint (r : PairSigns m) (a : Points m) : Module.End ℂ (lie r) :=
  (conjugation a).restrict (by
    rintro X ⟨hx, hx'⟩
    constructor
    · intro i j h
      exact (congrArg ((weight a i / weight a j).val * ·) (hx i j h)).trans (mul_zero _)
    · intro i j
      change (weight a i / weight a j).val * X i j = -(orientation i * orientation j) *
        ((weight a j.swap / weight a i.swap).val * X j.swap i.swap)
      rw [weight_swap, weight_swap, inv_div_inv, hx' i j, mul_left_comm])

theorem torus_stable (r : PairSigns m) (a : Points m) : torus r ≤ (torus r).comap (adjoint r a) := by
  intro X hX i j h
  exact (congrArg ((weight a i / weight a j).val * ·) (hX i j h)).trans (mul_zero _)

theorem chamber_stable (r : PairSigns m) (a : Points m) :
    ∀ X ∈ chamber r, adjoint r a X ∈ chamber r := by
  rintro X ⟨hX, hX'⟩
  constructor
  · intro i j h
    exact (congrArg ((weight a (.inl i) / weight a (.inl j)).val * ·) (hX i j h)).trans (mul_zero _)
  · intro i j
    exact (congrArg ((weight a (.inl i) / weight a (.inr j)).val * ·) (hX' i j)).trans (mul_zero _)

def lieDet (r : PairSigns m) (a : Points m) : ℂ :=
  quotientDet (V := ↥(lie r)) (torus r) (adjoint r a) (torus_stable r a)

def chamberDifference (r : PairSigns m) (a : Points m) : Module.End ℂ (chamber r) where
  toFun X := X - (adjoint r a).restrict (chamber_stable r a) X
  map_add' X Y := by rw [map_add]; exact add_sub_add_comm X Y _ _
  map_smul' c X := by rw [map_smul]; exact (smul_sub c X _).symm

def chamberDet (r : PairSigns m) (a : Points m) : ℂ :=
  LinearMap.det (M := ↥(chamber r)) (chamberDifference r a)

theorem denominator_inv (r : PairSigns m) {a : Points m} (ha : UnitaryOrdinary a) :
    denominator (values r a⁻¹) = star (denominator (values r a)) := by
  rw [denominator, denominator, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [star_sub, star_one, values, values, orbitValue_inv ha]

end EllipticConnected

open EllipticConnected

/-- The two connected determinants in the sign block model. -/
def RealEllipticConnectedStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m) (a : Points m),
    chamberDet r a = denominator (values r a) ∧
    lieDet r a = denominator (values r a) * denominator (values r a⁻¹)

open EllipticDenominator (lower difference)

/-- Comparison in equal split ranks, with both chamber determinants and both quotient
determinants. The sign is the parity of the number of opposite-sign pairs. -/
theorem RealEllipticConnectedStatement.comparison (hc : RealEllipticConnectedStatement)
    (hg : RealEllipticDiscriminantStatement) (hd : RealEllipticDenominatorStatement)
    {m : ℕ} (r : PairSigns m) {a : Points m}
    (ha : UnitaryOrdinary a) (hr : Function.Injective (eigenvalues a)) :
    ∃ (h : Stable a) (g : ∀ X ∈ lower m, EllipticDenominator.adjoint a X ∈ lower m),
      chamberDet r a ≠ 0 ∧ LinearMap.det (M := ↥(lower m)) (difference a g) ≠ 0 ∧
      (deltaII (orbitValue a) / deltaII (values r a)) /
        (deltaIV (discriminant a h) / deltaIV (lieDet r a)) =
        (-1 : ℂ) ^ (positive r * negative r) *
          (chamberDet r a / LinearMap.det (M := ↥(lower m)) (difference a g)) := by
  have hz := regular r hr
  obtain ⟨h, he⟩ := hg.comparison (values r a) hz (twice_halfDim m) (twice_qH r) ha hr
  obtain ⟨g, hdet⟩ := hd m a
  obtain ⟨hc₁, hc₂⟩ := hc m r a
  refine ⟨h, g, ?_⟩
  rw [hc₁, hdet, hc₂, denominator_inv r ha]
  rw [RealEllipticDiscriminantStatement.epsilonPhase, div_self (pow_ne_zero _ Complex.I_ne_zero),
    one_mul, phase_sign] at he
  exact ⟨hz, EllipticDenominator.product_ne_zero hr, he⟩

end Langlands.Endoscopy.Real
