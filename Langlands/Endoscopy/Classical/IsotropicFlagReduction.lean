import Langlands.Group.GL.TriangularParabolic
import Langlands.LinearAlgebra.EpsilonHermitian.Basic

/-! # Reduction of isotropic flags by successively reducing single vectors -/

noncomputable section

namespace Langlands.Endoscopy

open _root_.Matrix

variable {F : Type*} [Field F] {N : ℕ}

/-- The subgroup preserving each of the first `m` standard coordinate subspaces. -/
def initialFlag (F : Type*) [Field F] (N m : ℕ) : Subgroup (GeneralLinear N F) where
  carrier := {g | g.val.BlockTriangular (fun j => min j.val m)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' := by
    intro g hg
    let := g.invertible
    change (g⁻¹).val.BlockTriangular (fun j => min j.val m)
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

variable {m : ℕ} {a : GeneralLinear N F}

theorem mem_initialFlag_iff : a ∈ initialFlag F N m ↔
    ∀ i j : Fin N, j.val < m → j < i → a.val i j = 0 := by
  change (∀ ⦃i j : Fin N⦄, min j.val m < min i.val m → a.val i j = 0) ↔ _
  constructor
  · intro h i j hj hji
    exact h (i := i) (j := j) (by omega)
  · intro h i j hji
    exact h i j (by omega) (by omega)

theorem initialFlag_mulVec (ha : a ∈ initialFlag F N m) {x : Fin N → F}
    (hx : ∀ j : Fin N, m ≤ j.val → x j = 0) (i : Fin N) (hi : m ≤ i.val) :
    (a.val *ᵥ x) i = 0 := by
  change ∑ j, a.val i j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : m ≤ j.val
  · rw [hx j hj, mul_zero]
  · rw [mem_initialFlag_iff.mp ha i j (by omega) (by omega), zero_mul]

/-- Coordinates for a group preserving an ε-Hermitian form with `r` outer pairs.
The middle coordinates may carry an arbitrary remaining form. -/
structure IsotropicFlagCoordinates (G F : Type*) [Group G] [Field F] (N r : ℕ)
    (τ : _root_.RingInvo F) (ε : ℤˣ) where
  ρ : G →* GeneralLinear N F
  B : EpsilonHermitianForm τ ε (Fin N → F)
  size : 2 * r ≤ N
  axis : ∀ i : Fin N, i.val < r → ∀ x, B (Pi.single i 1) x = 0 ↔ x i.rev = 0
  invariant : ∀ g x y, B ((ρ g).val *ᵥ x) ((ρ g).val *ᵥ y) = B x y

namespace IsotropicFlagCoordinates

variable {G : Type*} [Group G] {r : ℕ} {τ : _root_.RingInvo F} {ε : ℤˣ}
  (C : IsotropicFlagCoordinates G F N r τ ε)

private theorem orthogonal (hm : m ≤ r) {x y : Fin N → F}
    (hx : ∀ i : Fin N, m ≤ i.val → x i = 0) (hy : ∀ i : Fin N, i.val < m → y i.rev = 0) :
    C.B x y = 0 := by
  have he : ∑ j, x j • Pi.single j (1 : F) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he, C.B.map_sum_left]
  apply Finset.sum_eq_zero
  intro j _
  rw [C.B.map_smul_left]
  rcases lt_or_ge j.val m with hj | hj
  · rw [(C.axis j (hj.trans_le hm) y).mpr (hy j hj), mul_zero]
  · rw [hx j hj, zero_mul]

private theorem move_inv (g : G) (x y : Fin N → F) :
    C.B ((C.ρ g⁻¹).val *ᵥ x) y = C.B x ((C.ρ g).val *ᵥ y) := by
  rw [← C.invariant g ((C.ρ g⁻¹).val *ᵥ x) y, Matrix.mulVec_mulVec, map_inv,
    Units.mul_inv, Matrix.one_mulVec]

/-- Preservation of an initial coordinate flag forces the opposite zero entries. -/
theorem tail_zero {g : G} (hm : m ≤ r) (hg : C.ρ g ∈ initialFlag F N m)
    (i j : Fin N) (hi : i.val < m) (hj : i < j.rev) : (C.ρ g).val i.rev j = 0 := by
  have hi' : C.ρ g⁻¹ ∈ initialFlag F N m := by
    rw [map_inv]; exact (initialFlag F N m).inv_mem hg
  have h := C.orthogonal (m := i.val + 1) (by omega)
    (x := (C.ρ g⁻¹).val *ᵥ Pi.single i 1) (y := Pi.single j 1) (by
      intro t ht
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact mem_initialFlag_iff.mp hi' t i hi (by omega)) (by
      intro t ht
      have hne : t.rev ≠ j := by
        intro he
        rw [← he, Fin.rev_rev] at hj
        omega
      simp [hne])
  rw [C.move_inv, C.axis i (hi.trans_le hm), Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact h

/-- Columns of a flag-preserving isometry have no entries below the diagonal
outside the middle square of side `N - 2*m`. -/
theorem outside_zero {g : G} (hm : m ≤ r) (hg : C.ρ g ∈ initialFlag F N m)
    (i j : Fin N) (hji : j < i) (hout : j.val < m ∨ i.rev.val < m) : (C.ρ g).val i j = 0 := by
  rcases hout with h | h
  · exact mem_initialFlag_iff.mp hg i j h hji
  · simpa only [Fin.rev_rev] using C.tail_zero hm hg i.rev j h (Fin.rev_lt_rev.mpr hji)

private theorem split_column {g : G} {i : Fin N} (hi : i.val < r)
    (hg : C.ρ g ∈ initialFlag F N i.val) :
    ∃ y z : Fin N → F, (C.ρ g).val *ᵥ Pi.single i 1 = y + z ∧
      (∀ j : Fin N, i ≤ j → y j = 0) ∧ z ≠ 0 ∧ C.B z z = 0 ∧
      (∀ j : Fin N, j < i → z j = 0 ∧ z j.rev = 0) := by
  let x := (C.ρ g).val *ᵥ Pi.single i 1
  let y := fun j : Fin N => if j < i then x j else 0
  have hsize := C.size
  have hy (j : Fin N) (hj : i.val ≤ j.val) : y j = 0 := ite_eq_right (not_lt.mpr hj)
  have ht (j : Fin N) (hj : j.val < i.val) : x j.rev = 0 := by
    have hji : j < i.rev := by rw [Fin.lt_def, Fin.val_rev]; omega
    simpa only [x, Matrix.mulVec_single_one, Matrix.col_apply] using
      C.tail_zero hi.le hg j i hj hji
  have ht' (j : Fin N) (hj : j.val < i.val) : y j.rev = 0 := by
    apply hy; rw [Fin.val_rev]; omega
  refine ⟨y, x - y, by change x = y + (x - y); abel, hy, ?_, ?_, ?_⟩
  · intro hz
    have hgi := (initialFlag F N i.val).inv_mem hg
    have ha := initialFlag_mulVec hgi hy i le_rfl
    rw [← sub_eq_zero.mp hz] at ha
    unfold x at ha
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
      Pi.single_eq_same] at ha
    exact one_ne_zero ha
  · have hxx : C.B x x = 0 := by
      unfold x
      rw [C.invariant, C.axis i hi]
      have hne : i.rev ≠ i := by intro e; have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega
      simp [hne]
    have hyx := C.orthogonal hi.le hy ht
    have hyy := C.orthogonal hi.le hy ht'
    rw [C.B.map_sub_left, C.B.map_sub_right, C.B.map_sub_right, hxx,
      C.B.apply_eq_zero_comm.mp hyx, hyx, hyy, sub_zero, sub_zero]
  · intro j hj
    simp only [Pi.sub_apply, ht j hj, ht' j hj, sub_self, and_true]
    exact sub_eq_zero.mpr (ite_eq_left hj).symm

/-- Reduction of a single isotropic vector supported away from the first and
last `i` axes. The chosen element preserves the preceding flag and sends
the vector into the first `i + 1` coordinates. -/
def ReducesLines (K : Subgroup G) : Prop :=
  ∀ i : Fin N, i.val < r → ∀ z : Fin N → F, z ≠ 0 → C.B z z = 0 →
    (∀ j : Fin N, j < i → z j = 0 ∧ z j.rev = 0) →
    ∃ k : K, C.ρ k.val ∈ initialFlag F N i.val ∧
      ∀ j : Fin N, i < j → ((C.ρ k.val).val *ᵥ z) j = 0

variable {C} {K : Subgroup G}

private theorem ReducesLines.step (h : C.ReducesLines K) {g : G} {i : Fin N}
    (hi : i.val < r) (hg : C.ρ g ∈ initialFlag F N i.val) :
    ∃ k : K, C.ρ (k.val * g) ∈ initialFlag F N (i.val + 1) := by
  obtain ⟨y, z, hsplit, hy, hz, hzz, hzero⟩ := C.split_column hi hg
  obtain ⟨k, hk, hkz⟩ := h i hi z hz hzz hzero
  have hkg : C.ρ (k.val * g) ∈ initialFlag F N i.val := by
    rw [map_mul]; exact (initialFlag F N i.val).mul_mem hk hg
  refine ⟨k, mem_initialFlag_iff.mpr ?_⟩
  intro l j hj hjl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
  · exact mem_initialFlag_iff.mp hkg l j hj' hjl
  · obtain rfl := Fin.ext hj'
    change ((C.ρ (k.val * g)).val.col j) l = 0
    rw [← Matrix.mulVec_single_one, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      hsplit, Matrix.mulVec_add, Pi.add_apply, hkz l hjl, add_zero]
    exact initialFlag_mulVec hk hy l hjl.le

/-- Successive reduction of the first `m` columns by left multiplication. -/
theorem ReducesLines.reduce (h : C.ReducesLines K) (g : G) (hm : m ≤ r) :
    ∃ k : K, C.ρ (k.val * g) ∈ initialFlag F N m := by
  induction m with
  | zero =>
    exact ⟨1, mem_initialFlag_iff.mpr fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    have := C.size
    obtain ⟨l, hl⟩ := h.step (i := ⟨m, by omega⟩) hm hk
    exact ⟨l * k, by simpa only [Subgroup.coe_mul, mul_assoc] using hl⟩

/-- The Iwasawa factorization for any subgroup containing the inverse image
of the initial flag stabilizer. -/
theorem ReducesLines.factor (h : C.ReducesLines K) {P : Subgroup G}
    (hp : ∀ g, C.ρ g ∈ initialFlag F N r → g ∈ P) (g : G) :
    ∃ (p : P) (k : K), g = p.val * k.val := by
  obtain ⟨k, hk⟩ := h.reduce g⁻¹ (le_refl r)
  exact ⟨⟨_, P.inv_mem (hp _ hk)⟩, k, by simp⟩

/-- A sufficient entrywise test for the parabolic. Only the entries below
the diagonal outside the central square are required to vanish. -/
theorem ReducesLines.factor_of_entries (h : C.ReducesLines K) {P : Subgroup G}
    (hp : ∀ g, (∀ i j : Fin N, j < i → j.val < r ∨ i.rev.val < r →
      (C.ρ g).val i j = 0) → g ∈ P) (g : G) :
    ∃ (p : P) (k : K), g = p.val * k.val :=
  h.factor (fun g hg => hp g (C.outside_zero le_rfl hg)) g

end IsotropicFlagCoordinates
end Langlands.Endoscopy
