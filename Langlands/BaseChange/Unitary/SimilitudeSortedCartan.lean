import Langlands.BaseChange.Unitary.SimilitudeTorusLattice
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeTwist
import Langlands.Shimura.Satake.TriangularMinors
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorted Cartan representatives and triangularity for unramified unitary similitude groups

See `SimilitudeSortedCartan.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open scoped WithZero

namespace Langlands.BaseChange.Unitary

section Sorting

variable {n : ℕ}

/-- The weight `∑ⱼ j · g(j)` of an integer vector indexed by `Fin n`. -/
def positionWeight (g : Fin n → ℤ) : ℤ := ∑ j : Fin n, ((j : ℕ) : ℤ) * g j

/-- Exchanging two positions changes the weight by `(a - b) (g(b) - g(a))`. -/
theorem positionWeight_comp_swap (g : Fin n → ℤ) (a b : Fin n) :
    positionWeight (g ∘ Equiv.swap a b) =
      positionWeight g + (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) * (g b - g a) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have h : positionWeight (g ∘ Equiv.swap a b) - positionWeight g =
      ∑ j : Fin n, ((j : ℕ) : ℤ) * (g (Equiv.swap a b j) - g j) := by
    simp only [positionWeight, ← Finset.sum_sub_distrib, Function.comp_apply, mul_sub]
  rw [Fintype.sum_eq_add a b hab (fun x hx => by
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, sub_self, mul_zero]),
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  linear_combination h

/-- Every integer vector has a decreasing rearrangement. -/
theorem exists_perm_antitone_comp (f : Fin n → ℤ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (f ∘ σ) :=
  ⟨Tuple.sort (OrderDual.toDual ∘ f), fun _ _ hab =>
    OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ f) hab)⟩

/-- Conjugating a transposition by the reversal of `Fin n`. -/
theorem swap_apply_rev (x y j : Fin n) :
    Equiv.swap x y j.rev = (Equiv.swap x.rev y.rev j).rev := by
  have hx : j.rev = x ↔ j = x.rev := Fin.rev_eq_iff
  have hy : j.rev = y ↔ j = y.rev := Fin.rev_eq_iff
  simp only [Equiv.swap_apply_def, hx, hy]
  split_ifs <;> simp

/-- The reversal of `Fin n` has at most one fixed point. -/
theorem eq_of_rev_eq_self {a b : Fin n} (ha : a.rev = a) (hb : b.rev = b) : a = b := by
  have h1 := congrArg Fin.val ha
  have h2 := congrArg Fin.val hb
  rw [Fin.val_rev] at h1 h2
  exact Fin.ext (by omega)

/-- An integer vector `f` with `f(j) + f(rev j)` constant has a decreasing rearrangement by a
permutation commuting with the reversal. Among such permutations one of minimal
`positionWeight` is decreasing: an increase `f(σ a) < f(σ b)` with `a < b` would be removed by a
transposition commuting with the reversal, or by a product of two of them, lowering the
weight. -/
theorem exists_perm_rev_antitone_comp (f : Fin n → ℤ) (v : ℤ) (hf : ∀ j, f j + f j.rev = v) :
    ∃ σ : Equiv.Perm (Fin n), (∀ j, σ j.rev = (σ j).rev) ∧ Antitone (f ∘ σ) := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ j, σ j.rev = (σ j).rev
  obtain ⟨σ, hσP, hmin⟩ := P.exists_min_image (fun σ => positionWeight (f ∘ σ))
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => rfl⟩⟩
  have hσ : ∀ j, σ j.rev = (σ j).rev := (Finset.mem_filter.mp hσP).2
  refine ⟨σ, hσ, ?_⟩
  set g : Fin n → ℤ := f ∘ σ with hgdef
  have hg (j : Fin n) : g j + g j.rev = v := by
    simp only [hgdef, Function.comp_apply, hσ]
    exact hf (σ j)
  have key (τ : Equiv.Perm (Fin n)) (hτ : ∀ j, τ j.rev = (τ j).rev) :
      positionWeight g ≤ positionWeight (g ∘ τ) := by
    have hmem : σ * τ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, hσ]⟩
    have h := hmin _ hmem
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at h
  intro a b hab
  by_contra hlt
  push Not at hlt
  change g a < g b at hlt
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hab' : (a : ℕ) < b := lt_of_le_of_ne hab (fun h => hne (Fin.ext h))
  have va := Fin.val_rev a
  have vb := Fin.val_rev b
  have ha := a.isLt
  have hb := b.isLt
  by_cases h1 : b = a.rev
  · have hba : b.rev = a := by rw [h1, Fin.rev_rev]
    have hτ : ∀ j, Equiv.swap a b j.rev = (Equiv.swap a b j).rev := by
      intro j
      rw [swap_apply_rev, ← h1, hba, Equiv.swap_comm]
    have hk := key _ hτ
    rw [positionWeight_comp_swap] at hk
    have hneg : (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) * (g b - g a) < 0 :=
      mul_neg_of_neg_of_pos (by omega) (by linarith)
    linarith
  by_cases h2 : a.rev = a
  · have hb2 : b.rev ≠ b := fun h => hne (eq_of_rev_eq_self h2 h)
    have hτ : ∀ j, Equiv.swap b.rev b j.rev = (Equiv.swap b.rev b j).rev := by
      intro j
      rw [swap_apply_rev, Fin.rev_rev, Equiv.swap_comm]
    have hk := key _ hτ
    rw [positionWeight_comp_swap] at hk
    have hga : g a + g a = v := by
      have := hg a
      rwa [h2] at this
    have hgb := hg b
    have h2v := congrArg Fin.val h2
    rw [Fin.val_rev] at h2v
    have hneg : ((((b.rev : Fin n) : ℕ) : ℤ) - ((b : ℕ) : ℤ)) * (g b - g b.rev) < 0 :=
      mul_neg_of_neg_of_pos (by omega) (by linarith)
    linarith
  by_cases h3 : b.rev = b
  · have hτ : ∀ j, Equiv.swap a a.rev j.rev = (Equiv.swap a a.rev j).rev := by
      intro j
      rw [swap_apply_rev, Fin.rev_rev, Equiv.swap_comm]
    have hk := key _ hτ
    rw [positionWeight_comp_swap] at hk
    have hgb : g b + g b = v := by
      have := hg b
      rwa [h3] at this
    have hga := hg a
    have h3v := congrArg Fin.val h3
    rw [Fin.val_rev] at h3v
    have hneg : (((a : ℕ) : ℤ) - (((a.rev : Fin n) : ℕ) : ℤ)) * (g a.rev - g a) < 0 :=
      mul_neg_of_neg_of_pos (by omega) (by linarith)
    linarith
  -- the generic case: `a`, `b`, `rev a`, `rev b` are distinct
  have hab_rev : a ≠ b.rev := fun h => h1 (by rw [h, Fin.rev_rev])
  have hrr : a.rev ≠ b.rev := fun h => hne (Fin.rev_injective h)
  have hnodup : [a, b, a.rev, b.rev].Nodup := by
    simp [hne, Ne.symm h2, hab_rev, h1, Ne.symm h3, hrr]
  have hcomm : Commute (Equiv.swap a b) (Equiv.swap a.rev b.rev) :=
    (Equiv.Perm.disjoint_swap_swap hnodup).commute
  have hτ : ∀ j, (Equiv.swap a b * Equiv.swap a.rev b.rev) j.rev =
      ((Equiv.swap a b * Equiv.swap a.rev b.rev) j).rev := by
    intro j
    rw [Equiv.Perm.mul_apply, swap_apply_rev a.rev b.rev j, Fin.rev_rev, Fin.rev_rev,
      swap_apply_rev, ← Equiv.Perm.mul_apply, ← hcomm.eq]
  have hk := key _ hτ
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, positionWeight_comp_swap,
    positionWeight_comp_swap] at hk
  simp only [Function.comp_apply] at hk
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab_rev) h3,
    Equiv.swap_apply_of_ne_of_ne h2 (Ne.symm h1)] at hk
  have hga := hg a
  have hgb := hg b
  have hneg : (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) * (g b - g a) < 0 :=
    mul_neg_of_neg_of_pos (by omega) (by linarith)
  have hsecond : ((((a.rev : Fin n) : ℕ) : ℤ) - (((b.rev : Fin n) : ℕ) : ℤ)) *
      (g b.rev - g a.rev) = (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) * (g b - g a) := by
    have e1 : (((a.rev : Fin n) : ℕ) : ℤ) - (((b.rev : Fin n) : ℕ) : ℤ) =
        ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by omega
    have e2 : g b.rev - g a.rev = g a - g b := by linarith
    rw [e1, e2]
    ring
  linarith

/-- Peeling off the entry at position `i` from a suffix sum. -/
theorem suffixSum_sub_eq (f : Fin n → ℤ) (i : Fin n) :
    SatakeAlgebra.suffixSum f (n - i) = f i + SatakeAlgebra.suffixSum f (n - (i + 1)) := by
  classical
  unfold SatakeAlgebra.suffixSum
  have hi := i.isLt
  have hset : Finset.univ.filter (fun x : Fin n => n - (n - i) ≤ (x : ℕ)) =
      insert i (Finset.univ.filter (fun x : Fin n => n - (n - (i + 1)) ≤ (x : ℕ))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hx : x = i
      · exact Or.inl hx
      · right
        have : (x : ℕ) ≠ i := fun e => hx (Fin.ext e)
        omega
    · rintro (h | h)
      · rw [h]
        omega
      · omega
  rw [hset, Finset.sum_insert]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  omega

/-- An integer vector is determined by its suffix sums. -/
theorem eq_of_forall_suffixSum_eq {f g : Fin n → ℤ}
    (h : ∀ j ≤ n, SatakeAlgebra.suffixSum f j = SatakeAlgebra.suffixSum g j) : f = g := by
  funext i
  have h1 := suffixSum_sub_eq f i
  have h2 := suffixSum_sub_eq g i
  rw [h (n - i) (by omega), h (n - (i + 1)) (by omega)] at h1
  linarith

end Sorting

section Valuation

variable {F : Type*} [Field F] (T : LocalFieldData F)

/-- The integers of a local field are the elements of normalized discrete valuation at most
one. -/
private theorem mem_integers_iff_discreteValuation_le_one' (x : F) :
    x ∈ T.Integers ↔ T.discreteValuation x ≤ 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  change ValuativeRel.valuation F x ≤ 1 ↔ e (ValuativeRel.valuation F x) ≤ 1
  rw [← map_one e]
  exact e.strictMono.le_iff_le.symm

/-- The normalized discrete valuation of a nonzero element in terms of its order. -/
private theorem discreteValuation_eq_exp_neg_ord {x : F} (hx : x ≠ 0) :
    T.discreteValuation x = WithZero.exp (-T.ord x) := by
  rw [LocalFieldData.ord, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]

end Valuation

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The conjugation of the coefficients preserves the normalized discrete valuation. -/
theorem discreteValuation_c (w : C.unitary.W) (y : C.unitary.B (C.unitary.bar w)) :
    (C.unitary.localData w).discreteValuation (C.unitary.c w y) =
      (C.unitary.localData (C.unitary.bar w)).discreteValuation y :=
  LocalField.normalizedMultiplicativeValuation_map (C.unitary.c w) (C.unitary.continuous_c w)
    (C.unitary.continuous_c_symm w) y

theorem matrixUnit_T_apply_ne (t : C.T) (w : C.unitary.W) {i j : Fin n} (hij : i ≠ j) :
    (C.matrixUnit t.val).val w i j = 0 :=
  congrFun ((C.mem_T_iff _).mp t.property hij) w

theorem isDiag_matrixUnit_T (t : C.T) (w : C.unitary.W) :
    ((C.matrixUnit t.val).val w).IsDiag :=
  fun _ _ hij => C.matrixUnit_T_apply_ne t w hij

/-- The diagonal orders of a diagonal similitude at an index and at the conjugate index, in
reversed positions, add up to the order of the multiplier. -/
theorem diagonalOrd_add_diagonalOrd_bar_rev (t : C.T) (w : C.unitary.W) (j : Fin n) :
    C.diagonalOrd t w j + C.diagonalOrd t (C.unitary.bar w) j.rev =
      (C.unitary.localData w).ord (C.scalar (C.multiplier t.val : S) w) := by
  have h := congrArg (fun X => X j j) (C.matrixUnit_mul_adjoint_at t.val w)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  rw [Matrix.mul_apply, Fintype.sum_eq_single j (fun k hk => by
    rw [C.matrixUnit_T_apply_ne t w (Ne.symm hk), zero_mul]), C.adjoint_entry] at h
  have hx : (C.matrixUnit t.val).val w j j ≠ 0 := C.linearMatrix_apply_diag_ne_zero t j w
  have hy : C.unitary.c w ((C.matrixUnit t.val).val (C.unitary.bar w) j.rev j.rev) ≠ 0 :=
    (map_ne_zero _).mpr (C.linearMatrix_apply_diag_ne_zero t j.rev (C.unitary.bar w))
  rw [← h, LocalFieldData.ord_mul _ hx hy, C.ord_c]
  rfl

theorem diagonalOrd_add_diagonalOrd_rev_of_bar_eq (t : C.T) {w : C.unitary.W}
    (hw : C.unitary.bar w = w) (j : Fin n) :
    C.diagonalOrd t w j + C.diagonalOrd t w j.rev =
      (C.unitary.localData w).ord (C.scalar (C.multiplier t.val : S) w) := by
  have h := C.diagonalOrd_add_diagonalOrd_bar_rev t w j
  rwa [hw] at h

/-- Decreasing diagonal orders at an index give decreasing diagonal orders at the conjugate
index. -/
theorem antitone_diagonalOrd_bar (t : C.T) {w : C.unitary.W}
    (h : Antitone (C.diagonalOrd t w)) : Antitone (C.diagonalOrd t (C.unitary.bar w)) := by
  intro a b hab
  have ha := C.diagonalOrd_add_diagonalOrd_bar_rev t w a.rev
  have hb := C.diagonalOrd_add_diagonalOrd_bar_rev t w b.rev
  rw [Fin.rev_rev] at ha hb
  have := h (Fin.rev_le_rev.mpr hab)
  linarith

theorem matrixUnit_conj_apply (g h : C.G) (w : C.unitary.W) :
    (C.matrixUnit (g * h * g⁻¹)).val w =
      (C.matrixUnit g).val w * (C.matrixUnit h).val w * (C.matrixUnit g⁻¹).val w := by
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
  rfl

theorem matrixUnit_inv_apply_of_eq_one {g : C.G} {w : C.unitary.W}
    (h : (C.matrixUnit g).val w = 1) : (C.matrixUnit g⁻¹).val w = 1 := by
  have he := congrFun (Units.mul_inv (C.matrixUnit g)) w
  rw [Pi.mul_apply, h, one_mul, Pi.one_apply, ← map_inv] at he
  exact he

theorem matrixUnit_inv_apply_of_eq_perm {g : C.G} {w : C.unitary.W} (σ : Equiv.Perm (Fin n))
    (h : (C.matrixUnit g).val w = σ.permMatrix (C.unitary.B w)) :
    (C.matrixUnit g⁻¹).val w = (σ⁻¹).permMatrix (C.unitary.B w) := by
  have he := congrFun (Units.mul_inv (C.matrixUnit g)) w
  rw [Pi.mul_apply, h, Pi.one_apply, ← map_inv] at he
  calc (C.matrixUnit g⁻¹).val w =
      ((σ⁻¹).permMatrix (C.unitary.B w) * σ.permMatrix (C.unitary.B w)) *
        (C.matrixUnit g⁻¹).val w := by
        rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, one_mul]
    _ = (σ⁻¹).permMatrix (C.unitary.B w) := by rw [mul_assoc, he, mul_one]

/-- Conjugating a diagonal similitude by a point that is a permutation matrix at one index
permutes its diagonal entries there. -/
theorem matrixUnit_conj_perm_apply (g : C.G) (t : C.T) {w : C.unitary.W}
    (σ : Equiv.Perm (Fin n)) (h : (C.matrixUnit g).val w = σ.permMatrix (C.unitary.B w)) :
    (C.matrixUnit (g * t.val * g⁻¹)).val w =
      Matrix.diagonal (fun j => (C.matrixUnit t.val).val w (σ j) (σ j)) := by
  ext i j
  rw [C.matrixUnit_conj_apply, h, C.matrixUnit_inv_apply_of_eq_perm σ h,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id, Matrix.diagonal_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm]
  split_ifs with hij
  · rw [hij]
  · exact C.matrixUnit_T_apply_ne t w (σ.injective.ne hij)

/-- Conjugating a diagonal similitude by a point that is a permutation matrix at one index and
the identity away from it and its conjugate gives a diagonal similitude. -/
theorem conj_mem_T (g : C.G) (t : C.T) {q : C.unitary.W} (σ : Equiv.Perm (Fin n))
    (hq : (C.matrixUnit g).val q = σ.permMatrix (C.unitary.B q))
    (hrest : ∀ z, z ≠ q → z ≠ C.unitary.bar q → (C.matrixUnit g).val z = 1) :
    g * t.val * g⁻¹ ∈ C.T := by
  rw [C.mem_T_iff]
  intro i j hij
  funext z
  change (C.matrixUnit (g * t.val * g⁻¹)).val z i j = 0
  have hdq : ((C.matrixUnit (g * t.val * g⁻¹)).val q).IsDiag := by
    rw [C.matrixUnit_conj_perm_apply g t σ hq]
    exact Matrix.isDiag_diagonal _
  by_cases hz : z = q
  · rw [hz]
    exact hdq hij
  by_cases hz' : z = C.unitary.bar q
  · rw [hz']
    exact C.isDiag_bar _ hdq hij
  · rw [C.matrixUnit_conj_apply, hrest z hz hz',
      C.matrixUnit_inv_apply_of_eq_one (hrest z hz hz'), one_mul, mul_one]
    exact C.matrixUnit_T_apply_ne t z hij

theorem diagonalOrd_conj_perm (g : C.G) (t t' : C.T) (ht : t'.val = g * t.val * g⁻¹)
    {q : C.unitary.W} (σ : Equiv.Perm (Fin n))
    (hq : (C.matrixUnit g).val q = σ.permMatrix (C.unitary.B q)) :
    C.diagonalOrd t' q = C.diagonalOrd t q ∘ σ := by
  funext j
  simp only [diagonalOrd, Function.comp_apply, linearMatrix_apply, ht,
    C.matrixUnit_conj_perm_apply g t σ hq, Matrix.diagonal_apply_eq]

theorem diagonalOrd_conj_of_eq_one (g : C.G) (t t' : C.T) (ht : t'.val = g * t.val * g⁻¹)
    {z : C.unitary.W} (hz : (C.matrixUnit g).val z = 1) :
    C.diagonalOrd t' z = C.diagonalOrd t z := by
  funext j
  simp only [diagonalOrd, linearMatrix_apply, ht, C.matrixUnit_conj_apply, hz,
    C.matrixUnit_inv_apply_of_eq_one hz, one_mul, mul_one]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- At each index there is a point of the hyperspecial level which is a permutation matrix
there, sorting the diagonal orders of a given diagonal similitude decreasingly, and which is the
identity away from the index and its conjugate. -/
theorem exists_perm_K_at (t : C.T) (q : C.unitary.W) :
    ∃ g ∈ C.K.subgroup, ∃ σ : Equiv.Perm (Fin n),
      (C.matrixUnit g).val q = σ.permMatrix (C.unitary.B q) ∧
      Antitone (C.diagonalOrd t q ∘ σ) ∧
      ∀ z, z ≠ q → z ≠ C.unitary.bar q → (C.matrixUnit g).val z = 1 := by
  by_cases hq : C.unitary.bar q = q
  · obtain ⟨σ, hσr, hσ⟩ := exists_perm_rev_antitone_comp (C.diagonalOrd t q) _
      (C.diagonalOrd_add_diagonalOrd_rev_of_bar_eq t hq)
    have he : ∀ k, σ⁻¹ (Fin.revPerm k) = Fin.revPerm (σ⁻¹ k) := by
      intro k
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Equiv.Perm.inv_eq_iff_eq, hσr,
        ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    obtain ⟨hiso, -⟩ := AntidiagonalCartan.perm_isometry
      (v := ValuativeRel.valuation (C.unitary.B q))
      (c := (C.unitary.fixedConj q hq).toRingHom) (F := C.unitary.B q) σ⁻¹ he
      (s := Finset.univ) (fun k hk => absurd (Finset.mem_univ k) hk)
    rw [inv_inv] at hiso
    obtain ⟨g, hg, hgq, hgz⟩ := C.exists_K_of_fixed hq _ hiso
    exact ⟨g, hg, σ, hgq, hσ, fun z hz _ => hgz z hz⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_antitone_comp (C.diagonalOrd t q)
    let k : Matrix.GeneralLinearGroup (Fin n) (C.unitary.B q) :=
      ⟨σ.permMatrix _, (σ⁻¹).permMatrix _,
        by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
        by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
    have hint (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
        τ.permMatrix (C.unitary.B q) i j ∈ (C.unitary.localData q).Integers := by
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    obtain ⟨g, hg, hgq, hgz⟩ := C.exists_K_of_split hq k (hint σ) (hint σ⁻¹)
    exact ⟨g, hg, σ, hgq, hσ, hgz⟩

/-- Conjugation by the hyperspecial level sorts the diagonal orders at one index and its
conjugate, leaving them unchanged elsewhere. -/
theorem exists_conj_sorted_at (t : C.T) (q : C.unitary.W) :
    ∃ g ∈ C.K.subgroup, ∃ t' : C.T, t'.val = g * t.val * g⁻¹ ∧
      Antitone (C.diagonalOrd t' q) ∧ Antitone (C.diagonalOrd t' (C.unitary.bar q)) ∧
      ∀ z, z ≠ q → z ≠ C.unitary.bar q → C.diagonalOrd t' z = C.diagonalOrd t z := by
  obtain ⟨g, hg, σ, hgq, hσ, hgz⟩ := C.exists_perm_K_at t q
  let t' : C.T := ⟨g * t.val * g⁻¹, C.conj_mem_T g t σ hgq hgz⟩
  have hq : Antitone (C.diagonalOrd t' q) := by
    rw [C.diagonalOrd_conj_perm g t t' rfl σ hgq]
    exact hσ
  exact ⟨g, hg, t', rfl, hq, C.antitone_diagonalOrd_bar t' hq,
    fun z hz hz' => C.diagonalOrd_conj_of_eq_one g t t' rfl (hgz z hz hz')⟩

/-- Every diagonal similitude is conjugate under the hyperspecial level to one whose diagonal
orders decrease at every index. -/
theorem exists_conj_sorted (t : C.T) :
    ∃ g ∈ C.K.subgroup, ∃ t' : C.T, t'.val = g * t.val * g⁻¹ ∧
      ∀ w, Antitone (C.diagonalOrd t' w) := by
  classical
  have : Fintype C.unitary.W := Fintype.ofFinite _
  suffices reduce : ∀ s : Finset C.unitary.W, (∀ w, C.unitary.bar w ∈ s ↔ w ∈ s) →
      ∀ t : C.T, (∀ w ∉ s, Antitone (C.diagonalOrd t w)) →
        ∃ g ∈ C.K.subgroup, ∃ t' : C.T, t'.val = g * t.val * g⁻¹ ∧
          ∀ w, Antitone (C.diagonalOrd t' w) by
    exact reduce Finset.univ (fun _ => by simp) t (fun w h => (h (Finset.mem_univ w)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs t ht
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hqs⟩
    · exact ⟨1, one_mem _, t, by rw [one_mul, inv_one, mul_one],
        fun w => ht w (Finset.notMem_empty w)⟩
    obtain ⟨g, hg, t', ht', hq, hbq, hrest⟩ := C.exists_conj_sorted_at t q
    let s' := (s.erase q).erase (C.unitary.bar q)
    have hs' : s' ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hqs)
    have hrev : Function.Involutive C.unitary.bar := C.unitary.bar_involutive
    have hstab (z : C.unitary.W) : C.unitary.bar z ∈ s' ↔ z ∈ s' := by
      have he : C.unitary.bar z = q ↔ z = C.unitary.bar q :=
        ⟨fun h => by rw [← h, hrev z], fun h => by rw [h, hrev q]⟩
      simp only [s', Finset.mem_erase, ne_eq, hrev.injective.eq_iff, he, hs]
      tauto
    have ht'' (z : C.unitary.W) (hz : z ∉ s') : Antitone (C.diagonalOrd t' z) := by
      by_cases hzq : z = q
      · rwa [hzq]
      by_cases hzc : z = C.unitary.bar q
      · rwa [hzc]
      have hzs : z ∉ s := fun h => hz (by simp [s', hzq, hzc, h])
      rw [hrest z hzq hzc]
      exact ht z hzs
    obtain ⟨g', hg', t'', ht''', hdone⟩ := ih s' hs' hstab t' ht''
    refine ⟨g' * g, mul_mem hg' hg, t'', ?_, hdone⟩
    rw [ht''', ht']
    group

/-- **Sorted Cartan decomposition**: every similitude lies in the double coset of the
hyperspecial level of a diagonal similitude whose diagonal orders decrease at every index. -/
theorem sorted_cartan (x : C.G) :
    ∃ k₁ ∈ C.K.subgroup, ∃ t : C.T, ∃ k₂ ∈ C.K.subgroup, x = k₁ * t.val * k₂ ∧
      ∀ w, Antitone (C.diagonalOrd t w) := by
  obtain ⟨k₁, hk₁, t, ht, k₂, hk₂, rfl⟩ := C.cartan x
  obtain ⟨g, hg, t', ht', hs⟩ := C.exists_conj_sorted ⟨t, ht⟩
  have ht'' : t'.val = g * t * g⁻¹ := ht'
  refine ⟨k₁ * g⁻¹, mul_mem hk₁ (inv_mem hg), t', g * k₂, mul_mem hg hk₂, ?_, hs⟩
  rw [ht'']
  group

/-- **Triangularity of the Cartan decomposition.** If `t₀ u` with `u` in the unitriangular
radical lies in the double coset of `t₁`, and the diagonal orders of `t₁` decrease at an index,
then at that index every suffix sum of the diagonal orders of `t₁` is at most the corresponding
suffix sum for `t₀`. -/
theorem suffixSum_le_of_mul_eq {t₀ t₁ : C.T} {u k k' : C.G} (hu : u ∈ C.N)
    (hk : k ∈ C.K.subgroup) (hk' : k' ∈ C.K.subgroup) (h : t₀.val * u = k * t₁.val * k')
    (w : C.unitary.W) (hs : Antitone (C.diagonalOrd t₁ w)) {j : ℕ} (hj : j ≤ n) :
    SatakeAlgebra.suffixSum (C.diagonalOrd t₁ w) j ≤
      SatakeAlgebra.suffixSum (C.diagonalOrd t₀ w) j := by
  classical
  let v := (C.unitary.localData w).discreteValuation
  let A := (C.matrixUnit k).val w
  let B := (C.matrixUnit k').val w
  let d : Fin n → C.unitary.B w := fun i => (C.matrixUnit t₁.val).val w i i
  have hU : (C.linearMatrix u : Matrix (Fin n) (Fin n) C.M).BlockTriangular id := hu.1
  have hX : (C.matrixUnit (t₀.val * u)).val w = A * Matrix.diagonal d * B := by
    rw [h, map_mul, map_mul, Units.val_mul, Units.val_mul]
    exact congrArg (fun M => A * M * B) (C.isDiag_matrixUnit_T t₁ w).diagonal_diag.symm
  have hprod (a b : Fin n) : (C.matrixUnit (t₀.val * u)).val w a b =
      (C.matrixUnit t₀.val).val w a a * (C.matrixUnit u).val w a b := by
    rw [map_mul, Units.val_mul, Pi.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single a
      (fun c hc => by rw [C.matrixUnit_T_apply_ne t₀ w (Ne.symm hc), zero_mul])]
  have htri : (A * Matrix.diagonal d * B).BlockTriangular id := by
    intro a b hab
    rw [← hX, hprod, (show (C.matrixUnit u).val w a b = 0 from congrFun (hU hab) w), mul_zero]
  have hl (i : Fin n) : v ((A * Matrix.diagonal d * B) i i) =
      WithZero.exp (-C.diagonalOrd t₀ w i) := by
    rw [← hX, hprod, (show (C.matrixUnit u).val w i i = 1 from congrFun (hu.2 i) w), mul_one]
    exact discreteValuation_eq_exp_neg_ord _ (C.linearMatrix_apply_diag_ne_zero t₀ i w)
  have hd (i : Fin n) : v (d i) = WithZero.exp (-C.diagonalOrd t₁ w i) :=
    discreteValuation_eq_exp_neg_ord _ (C.linearMatrix_apply_diag_ne_zero t₁ i w)
  have hA (a b : Fin n) : v (A a b) ≤ 1 :=
    (mem_integers_iff_discreteValuation_le_one' _ _).mp (hk.1 w a b)
  have hB (a b : Fin n) : v (B a b) ≤ 1 :=
    (mem_integers_iff_discreteValuation_le_one' _ _).mp (hk'.1 w a b)
  have hmono : StrictMono (SatakeAlgebra.lastEmb j hj) := by
    intro a b hab
    rw [Fin.lt_def, SatakeAlgebra.lastEmb_apply, SatakeAlgebra.lastEmb_apply]
    have := Fin.lt_def.mp hab
    omega
  have key := SatakeAlgebra.sum_emb_ge_of_triangular v hA hB hd htri hl
    (OrderEmbedding.ofStrictMono _ hmono) _
    (fun f => SatakeAlgebra.suffixSum_le_sum_emb hs f)
  simp only [OrderEmbedding.coe_ofStrictMono] at key
  rwa [SatakeAlgebra.sum_lastEmb] at key

end SimilitudeModel

end Langlands.BaseChange.Unitary
