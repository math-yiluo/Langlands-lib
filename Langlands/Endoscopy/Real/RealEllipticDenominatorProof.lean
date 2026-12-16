import Langlands.Endoscopy.Real.RealEllipticDenominatorStatement
import Mathlib.Tactic.FinCases

/-! # The twisted adjoint determinant in the split elliptic chart -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology

namespace EllipticDenominator

variable {m : ℕ}

/- A block contains the two root lines indexed by a fixed pair of planes. -/
private abbrev Block (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2} ⊕ Fin m
private abbrev Root (m : ℕ) := Fin 2 × Block m

private def first : Block m → Fin m
  | .inl p => p.val.1
  | .inr i => i

private def second : Block m → Half m
  | .inl p => some p.val.2
  | .inr _ => none

private def col (k : Root m) : Index m := .inl (some (first k.2))

private def row (k : Root m) : Index m :=
  if k.1 = 0 then .inl (second k.2) else .inr (second k.2)

private theorem pos_swap (i : Index m) : position m i + position m i.swap = 2*m+1 := by
  rcases i with (_ | i) | (_ | i) <;> simp [position] <;> omega

private theorem pos_root (k : Root m) :
    position m (col k) < position m (row k) ∧
    position m (col k) < position m (row k).swap := by
  rcases k with ⟨s, ⟨⟨i,j⟩, h⟩ | i⟩
  · change i < j at h
    fin_cases s <;> simp [col, row, first, second, position] <;> omega
  · fin_cases s <;> simp [col, row, first, second, position]

private theorem root_inj {k l : Root m} (hr : row k = row l) (hc : col k = col l) : k = l := by
  rcases k with ⟨s, ⟨⟨i,j⟩, h⟩ | i⟩ <;> rcases l with ⟨t, ⟨⟨u,v⟩, g⟩ | u⟩ <;>
    fin_cases s <;> fin_cases t <;> simp [col, row, first, second] at hr hc ⊢ <;> simp_all

private theorem has_root (i j : Index m) (h : position m j < position m i)
    (hs : position m j < position m i.swap) : ∃ k : Root m, row k = i ∧ col k = j := by
  have e := pos_swap i
  have hj : position m j < m := by omega
  rcases j with (_ | j) | (_ | j) <;> simp only [position] at hj <;> try omega
  rcases i with (_ | i) | (_ | i)
  · exact ⟨(0, .inr j), rfl, rfl⟩
  · exact ⟨(0, .inl ⟨(j,i), h⟩), rfl, rfl⟩
  · exact ⟨(1, .inr j), rfl, rfl⟩
  · exact ⟨(1, .inl ⟨(j,i), hs⟩), rfl, rfl⟩

/- The selected entry has its column before both the row and its opposite. -/
private def coords (m : ℕ) : lower m →ₗ[ℂ] (Root m → ℂ) where
  toFun X k := entry X.val (row k) (col k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coords_injective : Function.Injective (coords m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  have vanish (i j : Index m) (h : position m j < position m i)
      (hs : position m j < position m i.swap) : entry X.val i j = 0 := by
    obtain ⟨k, rfl, rfl⟩ := has_root i j h hs
    exact congrFun hX k
  apply Subtype.ext
  apply (Pi.basisFun ℂ (Index m)).ext
  intro j
  funext i
  rw [Pi.basisFun_apply]
  change entry X.val i j = 0
  by_cases h : position m i ≤ position m j
  · exact X.property.1 i j h
  replace h := lt_of_not_ge h
  rcases lt_trichotomy (position m j) (position m i.swap) with hs | hs | hs
  · exact vanish i j h hs
  · have eq : j = i.swap := by
      rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
        simp [position] at hs ⊢ <;> omega
    subst j
    have he := X.property.2 i i.swap
    rw [Sum.swap_swap] at he
    have hz : 2 * entry X.val i i.swap = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  · have ei := pos_swap i
    have ej := pos_swap j
    rw [X.property.2, vanish j.swap i.swap (by omega) (by rw [Sum.swap_swap]; exact hs), neg_zero]

private def matUnit (i j : Index m) : Operators m where
  toFun x := x j • Pi.single i (1 : ℂ)
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

private theorem entry_matUnit (r c i j : Index m) :
    entry (matUnit r c) i j = if i = r ∧ j = c then 1 else 0 := by
  change (Pi.single j 1 : Space m ℂ) c * (Pi.single r 1 : Space m ℂ) i = _
  by_cases g : j = c
  · simp [Pi.single_apply, g]
  · simp [Pi.single_apply, g, Ne.symm g]

private def skew (r c : Index m) : Operators m := matUnit r c - matUnit c.swap r.swap

private theorem swap_eq (i j : Index m) : i = j.swap ↔ i.swap = j := by
  constructor <;> intro h
  · rw [h, Sum.swap_swap]
  · rw [← h, Sum.swap_swap]

private theorem entry_skew (r c i j : Index m) :
    entry (skew r c) i j = (if i = r ∧ j = c then 1 else 0) -
      (if j.swap = r ∧ i.swap = c then 1 else 0) := by
  change entry (matUnit r c) i j - entry (matUnit c.swap r.swap) i j = _
  simp only [entry_matUnit, swap_eq i c, swap_eq j r, and_comm]

private def vector (k : Root m) : lower m := ⟨skew (row k) (col k), by
  constructor
  · intro i j hij
    have hp := (pos_root k).1
    have h : ¬(i = row k ∧ j = col k) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hij) hp
    have g : ¬(j.swap = row k ∧ i.swap = col k) := by
      rintro ⟨hr, hc⟩
      rw [← hr, ← hc] at hp
      have hi := pos_swap i
      have hj := pos_swap j
      omega
    rw [entry_skew, ite_eq_right h, ite_eq_right g, sub_self]
  · intro i j
    rw [entry_skew, entry_skew, Sum.swap_swap, Sum.swap_swap, neg_sub]⟩

private theorem coords_vector (k : Root m) : coords m (vector k) = Pi.single k 1 := by
  funext l
  change entry (skew (row k) (col k)) (row l) (col l) = _
  have h : ¬((col l).swap = row k ∧ (row l).swap = col k) := by
    rintro ⟨hr, hc⟩
    have hp := (pos_root k).2
    rw [← hr, ← hc, Sum.swap_swap] at hp
    exact (not_lt_of_ge (pos_root l).2.le) hp
  rw [entry_skew, ite_eq_right h, sub_zero, Pi.single_apply]
  by_cases e : l = k
  · simp [e]
  · rw [ite_eq_right (fun h => e (root_inj h.1 h.2)), ite_eq_right e]

private theorem coords_surjective : Function.Surjective (coords m) := by
  intro x
  refine ⟨∑ k, x k • vector k, ?_⟩
  rw [map_sum]
  funext l
  simp [map_smul, coords_vector, Finset.sum_apply, Pi.single_apply]

private def rootBasis (m : ℕ) : Module.Basis (Root m) ℂ (lower m) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (coords m) ⟨coords_injective, coords_surjective⟩)

private theorem rootBasis_apply (k : Root m) : rootBasis m k = vector k := by
  rw [rootBasis, Module.Basis.coe_ofEquivFun]
  let e := LinearEquiv.ofBijective (coords m) ⟨coords_injective, coords_surjective⟩
  exact (congrArg e.symm (coords_vector k).symm).trans (e.symm_apply_apply (vector k))

/- The multiplier is read at the destination of an axis. -/
private def twist : Index m → Index m
  | .inl none => .inr none
  | .inr none => .inl none
  | i => i

private def weight (a : Points m) : Index m → ℂˣ
  | .inl i => a i
  | .inr i => (a i)⁻¹

private theorem twist_involutive : Function.Involutive (twist (m := m)) := by
  rintro ((_ | i) | (_ | i)) <;> rfl

private theorem twist_swap (i : Index m) : twist i.swap = (twist i).swap := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private theorem weight_swap (a : Points m) (i : Index m) : weight a i.swap = (weight a i)⁻¹ := by
  cases i <;> simp [weight]

private theorem action_at (a : Points m) (x : Space m ℂ) (i : Index m) :
    action a x (twist i) = (weight a (twist i)).val * x i := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private theorem action_single (a : Points m) (i : Index m) :
    action a (Pi.single i 1) = (weight a (twist i)).val • Pi.single (twist i) 1 := by
  funext j
  obtain ⟨j, rfl⟩ := twist_involutive.surjective j
  rw [action_at]
  by_cases h : j = i
  · simp [h]
  · simp [h, twist_involutive.injective.ne h]

private theorem adjoint_matUnit (a : Points m) (i j : Index m) :
    adjoint a (matUnit i j) =
      (weight a (twist i) / weight a (twist j)).val • matUnit (twist i) (twist j) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (action a).surjective x
  rw [adjoint_apply]
  change action a (y j • (Pi.single i 1 : Space m ℂ)) =
    (weight a (twist i) / weight a (twist j)).val •
      (action a y (twist j) • (Pi.single (twist i) 1 : Space m ℂ))
  rw [map_smul, action_single, action_at, smul_smul, smul_smul,
    div_eq_mul_inv, Units.val_mul, mul_assoc, ← mul_assoc _ _ (y j), Units.inv_mul, one_mul,
    mul_comm]

private theorem adjoint_skew (a : Points m) (i j : Index m) :
    adjoint a (skew i j) =
      (weight a (twist i) / weight a (twist j)).val • skew (twist i) (twist j) := by
  rw [skew, map_sub, adjoint_matUnit, adjoint_matUnit, twist_swap, twist_swap,
    weight_swap, weight_swap, inv_div_inv, skew, smul_sub]

/- The last-plane blocks exchange the two lines. Ordinary blocks fix both. -/
private def moved (k : Root m) : Root m :=
  (match k.2 with | .inl _ => k.1 | .inr _ => 1 - k.1, k.2)

private def factor (a : Points m) (k : Root m) : ℂ :=
  (weight a (twist (row k)) / weight a (twist (col k))).val

private theorem adjoint_basis (a : Points m) (k : Root m) :
    adjoint a (rootBasis m k).val = factor a k • (rootBasis m (moved k)).val := by
  rw [rootBasis_apply, rootBasis_apply]
  change adjoint a (skew (row k) (col k)) = factor a k • skew (row (moved k)) (col (moved k))
  rw [adjoint_skew]
  rcases k with ⟨s, p | i⟩ <;> fin_cases s <;> rfl

private theorem stable (a : Points m) : ∀ X ∈ lower m, adjoint a X ∈ lower m := by
  intro X hX
  let x : lower m := ⟨X,hX⟩
  change adjoint a x.val ∈ lower m
  rw [← (rootBasis m).sum_repr x, Submodule.coe_sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [Submodule.coe_smul_of_tower, map_smul, adjoint_basis]
  exact (lower m).smul_mem _ ((lower m).smul_mem _ (rootBasis m (moved k)).property)

private theorem difference_basis (a : Points m) (k : Root m) :
    difference a (stable a) (rootBasis m k) =
      rootBasis m k - factor a k • rootBasis m (moved k) := by
  apply Subtype.ext
  change (rootBasis m k).val - adjoint a (rootBasis m k).val =
    (rootBasis m k).val - factor a k • (rootBasis m (moved k)).val
  rw [adjoint_basis]

private def blockMatrix (a : Points m) (b : Block m) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun s t => (if t = s then 1 else 0) -
    factor a (t,b) * (if (moved (t,b)).1 = s then 1 else 0)

private theorem matrix_difference (a : Points m) :
    LinearMap.toMatrix (rootBasis m) (rootBasis m) (difference a (stable a)) =
      Matrix.blockDiagonal (blockMatrix a) := by
  have repr (X : lower m) (k : Root m) : (rootBasis m).repr X k = coords m X k := by
    rw [rootBasis, Module.Basis.ofEquivFun_repr_apply]
    rfl
  ext ⟨s,b⟩ ⟨t,c⟩
  rw [LinearMap.toMatrix_apply, difference_basis, repr, Matrix.blockDiagonal_apply]
  have linear (X Y : lower m) (z : ℂ) : coords m (X - z • Y) = coords m X - z • coords m Y := rfl
  simp only [linear, rootBasis_apply, coords_vector]
  by_cases h : b = c
  · subst c
    simp [Pi.single_apply, blockMatrix, moved, eq_comm]
  · simp [moved, h]

private theorem det_ordinary (a : Points m) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (blockMatrix a (.inl p)).det = (1 - (a (some p.val.2) / a (some p.val.1)).val) *
      (1 - ((a (some p.val.1) * a (some p.val.2))⁻¹).val) := by
  simp [Matrix.det_fin_two, blockMatrix, moved]
  change (1 - (a (some p.val.2) / a (some p.val.1)).val) *
    (1 - ((a (some p.val.2))⁻¹ / a (some p.val.1)).val) = _
  rw [inv_div_left]
  simp

private theorem det_last (a : Points m) (i : Fin m) :
    (blockMatrix a (.inr i)).det = 1 - ((a (some i))⁻¹).val ^ 2 := by
  simp [Matrix.det_fin_two, blockMatrix, moved]
  change (a none / a (some i)).val * ((a none)⁻¹ / a (some i)).val = _
  rw [← Units.val_mul, div_mul_div_comm, mul_inv_cancel, one_div, ← sq]
  simp

end EllipticDenominator

open EllipticDenominator

theorem realEllipticDenominator : RealEllipticDenominatorStatement := by
  intro m a
  refine ⟨stable a, ?_⟩
  rw [← LinearMap.det_toMatrix (rootBasis m), matrix_difference, Matrix.det_blockDiagonal,
    Fintype.prod_sum_type]
  simp only [det_ordinary, det_last, product]

end Langlands.Endoscopy.Real
