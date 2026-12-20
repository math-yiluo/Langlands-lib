import Langlands.Endoscopy.Classical.ClassicalIwasawaStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalWingModel
import Langlands.Endoscopy.Classical.IsotropicFlagReduction
import Langlands.LinearAlgebra.EpsilonHermitian.Chord
import Langlands.Group.Unitary.EpsilonForm

/-!
# The Iwasawa decomposition for split even special orthogonal groups

For a `p`-adic field `F`, a discriminant `d` with square root `r` and a standard flag `s`, the
integral model of the wing `s.wing.getD r` is a compact open model for the Jacquet cell of `s`:
every element of `points m d` is a product of an element of the standard parabolic of `s` and an
element of that integral model.

In the coordinates of the wing basis the group preserves the split form
`(x, y) ↦ ∑ₖ xₖ y_{2m+1-k}`. The first `m` columns are reduced by integral isometries of
determinant one (a signed permutation followed by a chord reflection, corrected by the exchange
of the middle pair), via `IsotropicFlagCoordinates.ReducesLines.factor_of_entries`. An isometry
of determinant one which is upper triangular outside the central square is upper triangular, so
it lies in the standard parabolic.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks
open scoped _root_.Matrix

universe u

/-! ### The split form -/

section Split

variable {K : Type u} [Field K] {m : ℕ}

theorem size_sp (m : ℕ) : SplitBC.size .sp (m + 1) = 2 * (m + 1) := rfl

theorem rev_ne_self (x : Coord m) : x.rev ≠ x := by
  intro e
  have h := congrArg Fin.val e
  have hx := x.isLt
  have hs := size_sp m
  rw [Fin.val_rev] at h
  omega

theorem splitGram_apply (x y : Coord m) :
    ((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) x y =
      if x = y.rev then 1 else 0 := by
  simp [splitGram, monomial_apply]

theorem splitGram_symm (i j : Coord m) :
    ((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) j i =
      (((1 : ℤˣ) : ℤ) : K) * (AlgHom.id K K)
        (((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) i j) := by
  rw [splitGram_apply, splitGram_apply, Units.val_one, Int.cast_one, one_mul, AlgHom.id_apply]
  by_cases h : j = i.rev
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Fin.rev_rev])]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [e, Fin.rev_rev]))]

variable (K) in
theorem involutive_algHomId : Function.Involutive (AlgHom.id K K) := fun _ => rfl

variable (K m) in
/-- The split symmetric bilinear form `(x, y) ↦ ∑ₖ xₖ y_{2m+1-k}` on `K^{2m+2}`, whose Gram
matrix is `splitGram m`. -/
def splitForm : EpsilonHermitianForm (UnitaryGroup.ringInvo (AlgHom.id K K) (involutive_algHomId K))
    1 (Coord m → K) :=
  UnitaryGroup.epsilonFormOf (AlgHom.id K K) (involutive_algHomId K) 1
    ((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) splitGram_symm

theorem splitGram_mulVec (v : Coord m → K) :
    ((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K) *ᵥ v =
      fun k => v k.rev := by
  funext k
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k.rev]
  · rw [splitGram_apply, ite_eq_left (Fin.rev_rev k).symm, one_mul]
  · intro j _ hj
    rw [splitGram_apply, ite_eq_right (fun e => hj (by rw [e, Fin.rev_rev])), zero_mul]
  · simp

theorem splitForm_apply (x y : Coord m → K) : splitForm K m x y = ∑ k, x k * y k.rev := by
  rw [splitForm, UnitaryGroup.epsilonFormOf_apply]
  simp only [AlgHom.id_apply]
  rw [splitGram_mulVec]
  rfl

theorem splitForm_single_left (i : Coord m) (x : Coord m → K) :
    splitForm K m (Pi.single i 1) x = x i.rev := by
  rw [splitForm_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem splitForm_single_right (x : Coord m → K) (j : Coord m) :
    splitForm K m x (Pi.single j 1) = x j.rev := by
  rw [splitForm_apply, Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk
    have : k.rev ≠ j := fun e => hk (by rw [← e, Fin.rev_rev])
    simp [this]
  · simp

theorem splitForm_comm (x y : Coord m → K) : splitForm K m x y = splitForm K m y x := by
  rw [(splitForm K m).conj_swap y x, UnitaryGroup.conj_ringInvo, AlgHom.id_apply, Units.val_one,
    Int.cast_one, one_mul]

/-- Being fixed by the twist of `splitGram m` is invariance of the split form. -/
theorem twist_splitGram_iff (g : GeneralLinear (SplitBC.size .sp (m + 1)) K) :
    SelfDualBlocks.twist (splitGram m) g = g ↔
      ∀ x y, splitForm K m (g.val *ᵥ x) (g.val *ᵥ y) = splitForm K m x y := by
  rw [twist_eq_self_iff, splitForm, ← UnitaryGroup.mem_ofForm_iff_epsilonFormOf,
    UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]

/-- The inverse of an isometry of the split form is its transpose across the antidiagonal. -/
theorem inv_apply_of_invariant {g : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (hg : ∀ x y, splitForm K m (g.val *ᵥ x) (g.val *ᵥ y) = splitForm K m x y) (x y : Coord m) :
    (g⁻¹ : GeneralLinear _ K).val x y = g.val y.rev x.rev := by
  have h := hg (Pi.single x.rev 1) ((g⁻¹ : GeneralLinear _ K).val *ᵥ Pi.single y 1)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
    splitForm_single_right, splitForm_single_left, Fin.rev_rev, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply] at h
  exact h.symm

/-- An isometry of the split form with entries in a subring is invertible over that subring. -/
theorem mem_integralSubgroup_of_invariant (O : Subring K)
    {g : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (hg : ∀ x y, splitForm K m (g.val *ᵥ x) (g.val *ᵥ y) = splitForm K m x y)
    (hO : ∀ x y, g.val x y ∈ O) : g ∈ GeneralLinearGroup.integralSubgroup (Coord m) O := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨hO, fun x y => ?_⟩
  have := hO y.rev x.rev
  rw [← inv_apply_of_invariant hg] at this
  exact this

/-- An isometry of the split form has determinant `±1`. -/
theorem det_eq_one_or_of_twist {g : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (hg : SelfDualBlocks.twist (splitGram m) g = g) : g.val.det = 1 ∨ g.val.det = -1 := by
  have h := congrArg Matrix.det ((twist_eq_self_iff _ _).mp hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hJ := (Matrix.GeneralLinearGroup.det (splitGram m : GeneralLinear _ K)).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hJ
  have h2 : (g.val.det * g.val.det - 1) *
      ((splitGram m : GeneralLinear _ K) : Matrix (Coord m) (Coord m) K).det = 0 := by
    linear_combination h
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hJ)
  exact mul_self_eq_one_iff.mp h3

/-- An upper triangular isometry of the split form has determinant one: its diagonal entries
at `k` and `2m+1-k` are inverse to each other. -/
theorem det_eq_one_of_upper {t : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (ht : ∀ x y, splitForm K m (t.val *ᵥ x) (t.val *ᵥ y) = splitForm K m x y)
    (hu : ∀ x y : Coord m, y < x → t.val x y = 0) : t.val.det = 1 := by
  have hdiag : ∀ k : Coord m, t.val k k * t.val k.rev k.rev = 1 := by
    intro k
    have h := ht (Pi.single k 1) (Pi.single k.rev 1)
    rw [splitForm_single_left, Pi.single_eq_same, splitForm_apply,
      Finset.sum_eq_single k] at h
    · simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h
    · intro x _ hx
      simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [hu x.rev k.rev (Fin.rev_lt_rev.mpr hlt), mul_zero]
      · rw [hu x k hgt, zero_mul]
    · simp
  rw [Matrix.det_of_isUpperTriangular (fun x y h => hu x y h)]
  exact Finset.prod_ninvolution Fin.rev (fun k => hdiag k) (fun k _ => rev_ne_self k)
    (fun _ => Finset.mem_univ _) Fin.rev_rev

/-- On vectors supported in the coordinates `0, …, m + 1`, the split form only sees the middle
pair. -/
theorem splitForm_of_low (u v : Coord m → K) (hu : ∀ k : Coord m, m + 1 < k.val → u k = 0)
    (hv : ∀ k : Coord m, m + 1 < k.val → v k = 0) :
    splitForm K m u v = u (mid m) * v (mid' m) + u (mid' m) * v (mid m) := by
  rw [splitForm_apply,
    ← Finset.sum_subset (Finset.subset_univ ({mid m, mid' m} : Finset (Coord m))) ?_]
  · rw [Finset.sum_pair (mid_ne_mid' m), rev_mid, rev_mid']
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1 : k.val ≠ m := fun e => hk.1 (Fin.ext e)
    have h2 : k.val ≠ m + 1 := fun e => hk.2 (Fin.ext e)
    have hs := size_sp m
    have hk' := k.isLt
    by_cases h : m + 1 < k.val
    · rw [hu k h, zero_mul]
    · rw [hv k.rev (by rw [Fin.val_rev]; omega), mul_zero]

theorem mul_monomial_one_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (σ : Equiv.Perm (Fin N))
    (x y : Fin N) :
    (A * ((monomial σ 1 : GeneralLinear N K) : Matrix (Fin N) (Fin N) K)) x y = A x (σ y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
  · rw [monomial_apply, ite_eq_left rfl, Pi.one_apply, Units.val_one, mul_one]
  · intro k _ hk
    rw [monomial_apply, ite_eq_right hk, mul_zero]
  · simp

/-- An isometry of the split form of determinant one whose entries below the diagonal vanish,
except possibly the entry at `(m + 1, m)`, is upper triangular. -/
theorem upper_of_almost [NeZero (2 : K)] {g : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (hg : SelfDualBlocks.twist (splitGram m) g = g) (hdet : g.val.det = 1)
    (halm : ∀ x y : Coord m, y < x → (y.val < m ∨ x.rev.val < m) → g.val x y = 0) :
    ∀ x y : Coord m, y < x → g.val x y = 0 := by
  have hinv := (twist_splitGram_iff g).mp hg
  have hs := size_sp m
  have hlow : ∀ y x : Coord m, y.val ≤ m + 1 → m + 1 < x.val → g.val x y = 0 := by
    intro y x hy hx
    have hx' := x.isLt
    exact halm x y (Fin.lt_def.mpr (by omega)) (Or.inr (by rw [Fin.val_rev]; omega))
  have key : ∀ y y' : Coord m, y.val ≤ m + 1 → y'.val ≤ m + 1 →
      splitForm K m (Pi.single y 1) (Pi.single y' 1) =
        g.val (mid m) y * g.val (mid' m) y' + g.val (mid' m) y * g.val (mid m) y' := by
    intro y y' hy hy'
    rw [← hinv, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    exact splitForm_of_low _ _ (fun k hk => hlow y k hy hk) (fun k hk => hlow y' k hy' hk)
  have hM : (mid m).val ≤ m + 1 := by show m ≤ m + 1; omega
  have hM' : (mid' m).val ≤ m + 1 := le_refl _
  have h1 := key (mid m) (mid m) hM hM
  have h2 := key (mid' m) (mid' m) hM' hM'
  have h3 := key (mid m) (mid' m) hM hM'
  rw [splitForm_single_left, rev_mid, Pi.single_eq_of_ne (mid_ne_mid' m).symm] at h1
  rw [splitForm_single_left, rev_mid', Pi.single_eq_of_ne (mid_ne_mid' m)] at h2
  rw [splitForm_single_left, rev_mid, Pi.single_eq_same] at h3
  have h2K : (2 : K) ≠ 0 := NeZero.ne 2
  have hc : g.val (mid' m) (mid m) = 0 := by
    by_contra hc
    have ha : g.val (mid m) (mid m) = 0 := by
      have : (2 : K) * (g.val (mid m) (mid m) * g.val (mid' m) (mid m)) = 0 := by
        linear_combination -h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2K)).resolve_right hc
    have hb : g.val (mid m) (mid' m) ≠ 0 := by
      intro hb
      rw [ha, hb] at h3
      simp at h3
    have hd : g.val (mid' m) (mid' m) = 0 := by
      have : (2 : K) * (g.val (mid m) (mid' m) * g.val (mid' m) (mid' m)) = 0 := by
        linear_combination -h2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2K)).resolve_left hb
    have htw : SelfDualBlocks.twist (splitGram m) (g * swapMatrix m) = g * swapMatrix m := by
      rw [map_mul, hg, twist_swapMatrix]
    have htu : ∀ x y : Coord m, y < x → (g * swapMatrix m).val x y = 0 := by
      intro x y hxy
      rw [Units.val_mul, swapMatrix, mul_monomial_one_apply]
      have hxy' := Fin.lt_def.mp hxy
      have hx := x.isLt
      by_cases hy : y = mid m
      · subst hy
        rw [Equiv.swap_apply_left]
        have hxv : m < x.val := hxy'
        by_cases hx' : x.val = m + 1
        · rw [show x = mid' m from Fin.ext hx', hd]
        · exact hlow _ _ hM' (by omega)
      by_cases hy' : y = mid' m
      · subst hy'
        rw [Equiv.swap_apply_right]
        have hxv : m + 1 < x.val := hxy'
        exact hlow _ _ hM hxv
      rw [Equiv.swap_apply_of_ne_of_ne hy hy']
      have h1' : y.val ≠ m := fun e => hy (Fin.ext e)
      have h2' : y.val ≠ m + 1 := fun e => hy' (Fin.ext e)
      by_cases hym : y.val < m
      · exact halm x y hxy (Or.inl hym)
      · exact halm x y hxy (Or.inr (by rw [Fin.val_rev]; omega))
    have hdt := det_eq_one_of_upper ((twist_splitGram_iff _).mp htw) htu
    rw [Units.val_mul, Matrix.det_mul, hdet, det_swapMatrix, one_mul] at hdt
    exact h2K (by linear_combination -hdt)
  intro x y hxy
  by_cases h : y.val < m ∨ x.rev.val < m
  · exact halm x y hxy h
  · rw [not_or, not_lt, not_lt] at h
    have hxy' := Fin.lt_def.mp hxy
    have hx := x.isLt
    rw [Fin.val_rev] at h
    have hyv : y = mid m := Fin.ext (by show y.val = m; omega)
    have hxv : x = mid' m := Fin.ext (by show x.val = m + 1; omega)
    rw [hyv, hxv, hc]

end Split

/-! ### Reduction of one isotropic vector -/

section Reduce

variable {K : Type u} [Field K] {m : ℕ}

theorem rev_swap (x y t : Coord m) : (Equiv.swap x y t).rev = Equiv.swap x.rev y.rev t.rev :=
  Fin.rev_injective.map_swap x y t

/-- A permutation commuting with `Fin.rev`, moving `a` to `i.rev` and fixing every coordinate
outside `{a, a.rev, i, i.rev}`. -/
theorem exists_perm (i a : Coord m) :
    ∃ σ : Equiv.Perm (Coord m), σ a = i.rev ∧ (∀ y, σ y.rev = (σ y).rev) ∧
      ∀ y, y ≠ a → y ≠ a.rev → y ≠ i → y ≠ i.rev → σ y = y := by
  by_cases h1 : a = i.rev
  · exact ⟨1, h1, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  by_cases h2 : a = i
  · subst h2
    refine ⟨Equiv.swap a a.rev, Equiv.swap_apply_left _ _, fun y => ?_,
      fun y h _ _ h' => Equiv.swap_apply_of_ne_of_ne h h'⟩
    rw [rev_swap, Fin.rev_rev, Equiv.swap_comm]
  · have e1 : a ≠ a.rev := (rev_ne_self a).symm
    have e2 : i.rev ≠ a.rev := fun e => h2 (Fin.rev_injective e).symm
    have e3 : i.rev ≠ i := rev_ne_self i
    have e4 : a.rev ≠ i := fun e => h1 (by rw [← e, Fin.rev_rev])
    have hc : Commute (Equiv.swap a i.rev) (Equiv.swap a.rev i) := by
      apply Equiv.Perm.Disjoint.commute
      apply Equiv.Perm.disjoint_swap_swap
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨h1, e1, h2⟩, ⟨e2, e3⟩, e4, not_false⟩
    refine ⟨Equiv.swap a i.rev * Equiv.swap a.rev i, ?_, fun y => ?_, fun y ha har hi hir => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e1 h2, Equiv.swap_apply_left]
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rev_swap, rev_swap]
      simp only [Fin.rev_rev]
      exact DFunLike.congr_fun hc.eq y.rev
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne har hi,
        Equiv.swap_apply_of_ne_of_ne ha hir]

theorem single_mem_subring (O : Subring K) (y b : Coord m) :
    (Pi.single y (1 : K) : Coord m → K) b ∈ O := by
  by_cases h : b = y
  · rw [h, Pi.single_eq_same]; exact O.one_mem
  · rw [Pi.single_eq_of_ne h]; exact O.zero_mem

theorem monomial_one_mem_subring (O : Subring K) (σ : Equiv.Perm (Coord m)) (x y : Coord m) :
    ((monomial σ 1 : GeneralLinear (SplitBC.size .sp (m + 1)) K) :
      Matrix (Coord m) (Coord m) K) x y ∈ O := by
  rw [monomial_apply]
  split_ifs
  · rw [Pi.one_apply, Units.val_one]; exact O.one_mem
  · exact O.zero_mem

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- One step of the column reduction: a nonzero isotropic vector `z` vanishing at the
coordinates `j` and `2m+1-j` for `j < i` is moved onto the axis `i` by an integral isometry of
determinant one which fixes the coordinate vectors before `i` up to the initial flag. -/
theorem exists_reduce (v : Valuation K Γ) {i : Coord m} (hi : i.val < m) {z : Coord m → K}
    (hz : z ≠ 0) (hzz : splitForm K m z z = 0)
    (hzero : ∀ j : Coord m, j < i → z j = 0 ∧ z j.rev = 0) :
    ∃ κ : GeneralLinear (SplitBC.size .sp (m + 1)) K,
      SelfDualBlocks.twist (splitGram m) κ = κ ∧ κ.val.det = 1 ∧
      κ ∈ GeneralLinearGroup.integralSubgroup (Coord m) v.integer ∧
      κ ∈ initialFlag K (SplitBC.size .sp (m + 1)) i.val ∧
      ∀ j, j ≠ i → (κ.val *ᵥ z) j = 0 := by
  have hs := size_sp m
  have hi' := i.isLt
  -- the pivot: a coordinate of maximal valuation
  obtain ⟨a, -, ha⟩ :=
    Finset.exists_max_image Finset.univ (fun b => v (z b)) ⟨i, Finset.mem_univ i⟩
  have hza : z a ≠ 0 := by
    intro h0
    apply hz
    funext b
    have hb := ha b (Finset.mem_univ _)
    rw [h0, map_zero] at hb
    exact (Valuation.zero_iff v).mp (le_antisymm hb zero_le)
  have hlt : ∀ y : Coord m, y < i → y ≠ a ∧ y ≠ a.rev ∧ y ≠ i ∧ y ≠ i.rev := by
    intro y hy
    have hyv := Fin.lt_def.mp hy
    refine ⟨fun e => hza (by rw [← e]; exact (hzero y hy).1), fun e => hza ?_, ne_of_lt hy,
      fun e => ?_⟩
    · have := (hzero y hy).2
      rwa [e, Fin.rev_rev] at this
    · have := congrArg Fin.val e
      rw [Fin.val_rev] at this
      omega
  obtain ⟨σ, hσa, hσrev, hσfix⟩ := exists_perm i a
  have hσlt : ∀ y : Coord m, y < i → σ y = y := fun y hy =>
    hσfix y (hlt y hy).1 (hlt y hy).2.1 (hlt y hy).2.2.1 (hlt y hy).2.2.2
  -- the normalized vector
  obtain ⟨w, hw⟩ : ∃ w : Coord m → K, w = (z a)⁻¹ • z := ⟨_, rfl⟩
  have hwz : z a • w = z := by rw [hw, smul_smul, mul_inv_cancel₀ hza, one_smul]
  have hwa : w a = 1 := by rw [hw, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hza]
  have hwint : ∀ b, w b ∈ v.integer := by
    intro b
    rw [Valuation.mem_integer_iff, hw, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ ((Valuation.pos_iff v).mpr hza)).mpr (ha b (Finset.mem_univ _))
  -- the signed permutation moving the pivot to `i.rev`
  obtain ⟨π, hπ⟩ : ∃ π : GeneralLinear (SplitBC.size .sp (m + 1)) K, π = monomial σ 1 :=
    ⟨_, rfl⟩
  have hπtw : SelfDualBlocks.twist (splitGram m) π = π := by
    rw [hπ]
    exact twist_monomial _ _ _ _ (fun y => hσrev y) (fun y => by simp)
  have hπinv := (twist_splitGram_iff π).mp hπtw
  have hπapply : ∀ (x : Coord m → K) (y : Coord m), (π.val *ᵥ x) y = x (σ.symm y) := by
    intro x y
    rw [hπ, monomial_mulVec_apply, Pi.one_apply, Units.val_one, one_mul]
  obtain ⟨w', hw'⟩ : ∃ w' : Coord m → K, w' = π.val *ᵥ w := ⟨_, rfl⟩
  have hw'rev : w' i.rev = 1 := by
    rw [hw', hπapply, show σ.symm i.rev = a from (Equiv.symm_apply_eq σ).mpr hσa.symm, hwa]
  have hw'lt : ∀ y : Coord m, y < i → w' y.rev = 0 := by
    intro y hy
    have h2 : σ.symm y.rev = y.rev := by rw [Equiv.symm_apply_eq, hσrev, hσlt y hy]
    rw [hw', hπapply, h2, hw, Pi.smul_apply, (hzero y hy).2, smul_zero]
  have hw'int : ∀ b, w' b ∈ v.integer := fun b => by rw [hw', hπapply]; exact hwint _
  have hiri : i.rev ≠ i := rev_ne_self i
  have hww : splitForm K m w' w' = 0 := by
    rw [hw', hπinv, hw, (splitForm K m).map_smul_left, (splitForm K m).map_smul_right, hzz,
      zero_mul, mul_zero]
  -- the chord reflection sending `w'` to the axis vector at `i`
  have he : splitForm K m w' w' = splitForm K m (Pi.single i 1) (Pi.single i 1) := by
    rw [hww, splitForm_single_left, Pi.single_eq_of_ne hiri]
  have hpv : splitForm K m w' (w' - Pi.single i 1) = -1 := by
    rw [(splitForm K m).map_sub_right, hww, splitForm_single_right, hw'rev, zero_sub]
  have hp : splitForm K m w' (w' - Pi.single i 1) ≠ 0 := by
    rw [hpv]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨χ, hχ⟩ : ∃ χ : GeneralLinear (SplitBC.size .sp (m + 1)) K,
      χ = EpsilonHermitianForm.chordMatrix he hp := ⟨_, rfl⟩
  have hχapply : ∀ x, χ.val *ᵥ x =
      x + splitForm K m x (w' - Pi.single i 1) • (w' - Pi.single i 1) := by
    intro x
    rw [hχ, EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_apply, hpv,
      inv_neg, inv_one, mul_neg_one, neg_smul, sub_neg_eq_add]
  have hχentry : ∀ x y : Coord m, χ.val x y =
      (Pi.single y (1 : K) : Coord m → K) x +
        (w' - Pi.single i 1 : Coord m → K) y.rev * (w' - Pi.single i 1 : Coord m → K) x := by
    intro x y
    have h := congrFun (hχapply (Pi.single y 1)) x
    rw [Matrix.mulVec_single_one, Matrix.col_apply, splitForm_single_left] at h
    rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hχinv : ∀ x y, splitForm K m (χ.val *ᵥ x) (χ.val *ᵥ y) = splitForm K m x y := by
    intro x y
    rw [hχ, EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chordMatrix_mulVec]
    exact EpsilonHermitianForm.chordMap_pair he hp x y
  have hχtw : SelfDualBlocks.twist (splitGram m) χ = χ := (twist_splitGram_iff χ).mpr hχinv
  have hχw' : χ.val *ᵥ w' = Pi.single i 1 := by
    rw [hχ, EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_source]
  -- integrality
  have hu_int : ∀ b, (w' - Pi.single i 1 : Coord m → K) b ∈ v.integer := fun b =>
    v.integer.sub_mem (hw'int b) (single_mem_subring _ i b)
  have hχint : χ ∈ GeneralLinearGroup.integralSubgroup (Coord m) v.integer :=
    mem_integralSubgroup_of_invariant v.integer hχinv (fun x y => by
      rw [hχentry]
      exact v.integer.add_mem (single_mem_subring _ y x)
        (v.integer.mul_mem (hu_int _) (hu_int _)))
  have hπint : π ∈ GeneralLinearGroup.integralSubgroup (Coord m) v.integer :=
    mem_integralSubgroup_of_invariant v.integer hπinv (fun x y => by
      rw [hπ]; exact monomial_one_mem_subring _ σ x y)
  -- the initial flag
  have hπflag : π ∈ initialFlag K (SplitBC.size .sp (m + 1)) i.val := by
    rw [mem_initialFlag_iff]
    intro x y hy hxy
    rw [hπ, monomial_apply, hσlt y (Fin.lt_def.mpr hy), ite_eq_right hxy.ne']
  have hχflag : χ ∈ initialFlag K (SplitBC.size .sp (m + 1)) i.val := by
    rw [mem_initialFlag_iff]
    intro x y hy hxy
    have hyi : y < i := Fin.lt_def.mpr hy
    have hyr : y.rev ≠ i := by
      intro e
      have := congrArg Fin.val e
      rw [Fin.val_rev] at this
      omega
    rw [hχentry, Pi.single_eq_of_ne hxy.ne', Pi.sub_apply, hw'lt y hyi,
      Pi.single_eq_of_ne hyr, sub_zero, zero_mul, add_zero]
  -- the product
  have hπz : π.val *ᵥ z = z a • w' := by rw [hw', ← Matrix.mulVec_smul, hwz]
  have hκ0z : (χ * π).val *ᵥ z = z a • Pi.single i 1 := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hπz, Matrix.mulVec_smul, hχw']
  have hκ0tw : SelfDualBlocks.twist (splitGram m) (χ * π) = χ * π := by
    rw [map_mul, hχtw, hπtw]
  have hκ0int := (GeneralLinearGroup.integralSubgroup (Coord m) v.integer).mul_mem hχint hπint
  have hκ0flag := (initialFlag K (SplitBC.size .sp (m + 1)) i.val).mul_mem hχflag hπflag
  have hfin : ∀ κ : GeneralLinear (SplitBC.size .sp (m + 1)) K,
      κ.val *ᵥ z = z a • Pi.single i 1 → ∀ j, j ≠ i → (κ.val *ᵥ z) j = 0 := by
    intro κ hκ j hj
    rw [hκ, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  rcases det_eq_one_or_of_twist hκ0tw with hd | hd
  · exact ⟨χ * π, hκ0tw, hd, hκ0int, hκ0flag, hfin _ hκ0z⟩
  -- correct the determinant by the exchange of the middle pair
  have hmid : ∀ y : Coord m, y.val < m → Equiv.swap (mid m) (mid' m) y = y := by
    intro y hy
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have : y.val = m := congrArg Fin.val e
      omega
    · intro e
      have : y.val = m + 1 := congrArg Fin.val e
      omega
  have hStw : SelfDualBlocks.twist (splitGram m) (swapMatrix m : GeneralLinear _ K) =
      swapMatrix m := twist_swapMatrix
  have hSint : (swapMatrix m : GeneralLinear _ K) ∈
      GeneralLinearGroup.integralSubgroup (Coord m) v.integer :=
    mem_integralSubgroup_of_invariant v.integer ((twist_splitGram_iff _).mp hStw)
      (fun x y => monomial_one_mem_subring _ _ x y)
  have hSflag : (swapMatrix m : GeneralLinear _ K) ∈
      initialFlag K (SplitBC.size .sp (m + 1)) i.val := by
    rw [mem_initialFlag_iff]
    intro x y hy hxy
    rw [swapMatrix, monomial_apply, hmid y (by omega), ite_eq_right hxy.ne']
  have hSe : (swapMatrix m : GeneralLinear _ K).val *ᵥ Pi.single i 1 = Pi.single i 1 := by
    funext x
    rw [Matrix.mulVec_single_one, Matrix.col_apply, swapMatrix, monomial_apply, hmid i hi,
      Pi.single_apply, Pi.one_apply, Units.val_one]
  refine ⟨swapMatrix m * (χ * π), by rw [map_mul, hStw, hκ0tw], ?_,
    (GeneralLinearGroup.integralSubgroup _ _).mul_mem hSint hκ0int,
    (initialFlag K _ i.val).mul_mem hSflag hκ0flag, hfin _ ?_⟩
  · rw [Units.val_mul, Matrix.det_mul, det_swapMatrix, hd]
    norm_num
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hκ0z, Matrix.mulVec_smul, hSe]

end Reduce

/-! ### Middle block matrices and the parabolic without wing -/

section Widen

variable {K : Type u} [Field K] {m : ℕ}

/-- A middle block matrix lies in the parabolic of a widened set of cuts, whose labels vanish
on the binary plane. -/
theorem mem_parabolic_widen_of_isMiddleBlock (c : Cuts m)
    {Q : GeneralLinear (SplitBC.size .sp (m + 1)) K}
    (hQ : IsMiddleBlock (Q : Matrix (Coord m) (Coord m) K)) :
    Q ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic K := by
  rw [SelfDualBlocks.mem_parabolic_iff K (SplitBC.cutLabel_monotone c.widen)]
  intro x y hxy
  by_contra h
  have hlab : ∀ z : Coord m, ((z : ℕ) = m ∨ (z : ℕ) = m + 1) →
      SplitBC.cutLabel .sp c.widen z = 0 := by
    rintro z (hz | hz)
    · rw [show z = mid m from Fin.ext hz]; exact cutLabel_widen_mid c
    · rw [show z = mid' m from Fin.ext hz]; exact cutLabel_widen_mid' c
  rcases hQ x y h with hv | ⟨hx, hy⟩
  · rw [Fin.ext hv] at hxy
    exact lt_irrefl _ hxy
  · rw [hlab x hx, hlab y hy] at hxy
    exact lt_irrefl _ hxy

end Widen

/-! ### The Iwasawa decomposition -/

open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

section Iwasawa

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- The coordinates of a wing basis: `g ↦ W⁻¹ g W` for the wing basis `W` of `r`. -/
def wingRep (r : {r : F.Carrier // r ^ 2 = d.val}) :
    points m d →* GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier :=
  (MulAut.conj (wingBasis m r.1 (wing_ne_zero r))⁻¹).toMonoidHom.comp (points m d).subtype

theorem wingRep_apply (r : {r : F.Carrier // r ^ 2 = d.val}) (g : points m d) :
    wingRep F r g = (wingBasis m r.1 (wing_ne_zero r))⁻¹ * (g : GeneralLinear _ F.Carrier) *
      wingBasis m r.1 (wing_ne_zero r) := by
  simp [wingRep]

/-- In wing coordinates an element of the group is an isometry of the split form of
determinant one. -/
theorem wingRep_mem (r : {r : F.Carrier // r ^ 2 = d.val}) (g : points m d) :
    SelfDualBlocks.twist (splitGram m) (wingRep F r g) = wingRep F r g ∧
      (wingRep F r g).val.det = 1 := by
  have hg : wingBasis m r.1 (wing_ne_zero r) * wingRep F r g *
      (wingBasis m r.1 (wing_ne_zero r))⁻¹ ∈ points m d := by
    simp [wingRep_apply, mul_assoc]
  rw [conj_mem_points_iff, wingBasis_twist_form (wing_ne_zero r) r.2, MonoidHom.mem_ker] at hg
  refine ⟨hg.1, ?_⟩
  have h := congrArg Units.val hg.2
  rwa [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at h

/-- The split group in the coordinates of a wing basis, with the split form. -/
def wingCoordinates (r : {r : F.Carrier // r ^ 2 = d.val}) :
    IsotropicFlagCoordinates (points m d) F.Carrier (SplitBC.size .sp (m + 1)) m
      (UnitaryGroup.ringInvo (AlgHom.id F.Carrier F.Carrier) (involutive_algHomId F.Carrier))
      1 where
  ρ := wingRep F r
  B := splitForm F.Carrier m
  size := by rw [size_sp]; omega
  axis i _ x := by rw [splitForm_single_left]
  invariant g := (twist_splitGram_iff _).mp (wingRep_mem F r g).1

/-- The integral model of the wing reduces every isotropic line. -/
theorem wingReducesLines (s : StandardFlag m d) (r : {r : F.Carrier // r ^ 2 = d.val}) :
    (wingCoordinates F (s.wing.getD r)).ReducesLines
      (integralModel F (⟨s.cuts, some (s.wing.getD r)⟩ : StandardFlag m d)) := by
  intro i hi z hz hzz hzero
  obtain ⟨κ, htw, hdet, hint, hflag, hkill⟩ :=
    exists_reduce (ValuativeRel.valuation F.Carrier) hi hz hzz hzero
  have hk : wingBasis m (s.wing.getD r).1 (wing_ne_zero _) * κ *
      (wingBasis m (s.wing.getD r).1 (wing_ne_zero _))⁻¹ ∈ points m d := by
    rw [conj_mem_points_iff, wingBasis_twist_form (wing_ne_zero _) (s.wing.getD r).2]
    refine ⟨htw, MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  have hρ : wingRep F (s.wing.getD r) ⟨_, hk⟩ = κ := by
    simp [wingRep_apply, mul_assoc]
  refine ⟨⟨⟨_, hk⟩, ?_⟩, ?_, ?_⟩
  · rw [integralModel, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup]
    change (wingBasis m (s.wing.getD r).1 (wing_ne_zero _))⁻¹ *
      (wingBasis m (s.wing.getD r).1 (wing_ne_zero _) * κ *
        (wingBasis m (s.wing.getD r).1 (wing_ne_zero _))⁻¹) *
          wingBasis m (s.wing.getD r).1 (wing_ne_zero _) ∈ _
    simpa [mul_assoc] using hint
  · change wingRep F (s.wing.getD r) ⟨_, hk⟩ ∈ _
    rw [hρ]
    exact hflag
  · intro j hj
    change ((wingRep F (s.wing.getD r) ⟨_, hk⟩).val *ᵥ z) j = 0
    rw [hρ]
    exact hkill j hj.ne'

/-- An element whose wing coordinates are upper triangular outside the central square lies in
the standard parabolic. -/
theorem mem_standardParabolic_of_wingRep (s : StandardFlag m d)
    (r : {r : F.Carrier // r ^ 2 = d.val}) (g : points m d)
    (hg : ∀ i j : Coord m, j < i → j.val < m ∨ i.rev.val < m →
      (wingRep F (s.wing.getD r) g).val i j = 0) :
    g ∈ (standardParabolic F s).P := by
  obtain ⟨htw, hdet⟩ := wingRep_mem F (s.wing.getD r) g
  have hup : wingRep F (s.wing.getD r) g ∈ upperTriangularSubgroup _ F.Carrier :=
    (mem_upperTriangularSubgroup_iff _).mpr (upper_of_almost htw hdet hg)
  show g ∈ (Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier)).comap (points m d).subtype
  rw [Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup, Subgroup.coe_subtype]
  rcases s with ⟨c, _ | r0⟩
  · have hP := (shape (SplitBC.cutLabel .sp c.widen)).upperTriangularSubgroup_le_parabolic
      F.Carrier hup
    have hB := mem_parabolic_widen_of_isMiddleBlock c (isMiddleBlock_wingBasis r.1 (wing_ne_zero r))
    have hB' := mem_parabolic_widen_of_isMiddleBlock c
      (isMiddleBlock_wingBasis_inv r.1 (wing_ne_zero r))
    have hgB : (g : GeneralLinear _ F.Carrier) = wingBasis m r.1 (wing_ne_zero r) *
        wingRep F r g * (wingBasis m r.1 (wing_ne_zero r))⁻¹ := by
      simp [wingRep_apply, mul_assoc]
    change (1 : GeneralLinear _ F.Carrier)⁻¹ * (g : GeneralLinear _ F.Carrier) * 1 ∈
      (shape (SplitBC.cutLabel .sp c.widen)).parabolic F.Carrier
    rw [inv_one, one_mul, mul_one, hgB]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hB hP) hB'
  · have hP := (shape (SplitBC.cutLabel .sp c.finish)).upperTriangularSubgroup_le_parabolic
      F.Carrier hup
    rw [wingRep_apply] at hP
    exact hP

end Iwasawa

/-- The Iwasawa decomposition of the split even special orthogonal group with respect to the
integral model of the wing. -/
theorem splitIwasawaStatement : SplitIwasawaStatement.{u} := by
  intro p _ F m d r s
  exact ⟨isCompact_wingModel F s r, isOpen_wingModel F s r, long_mem_wingModel F s r,
    (wingReducesLines F s r).factor_of_entries
      (fun g hg => mem_standardParabolic_of_wingRep F s r g hg)⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
