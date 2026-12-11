import Langlands.Group.GL.Maps
import Langlands.BaseChange.Unitary.FrobeniusFactorCoordinates
import Langlands.Group.GL.BruhatNormalForm

/-!
# Block embeddings of general linear groups

For an embedding `ι : β ↪ Fin n` of a finite index type, `blockEmbed ι : GL_β(R) →* GL_n(R)`
places a matrix on the coordinates `ι(β)` and the identity on the complement. It preserves
upper and lower unipotent matrices when `ι` is monotone, diagonal matrices and integral
matrices, and it is continuous. For two distinct coordinates `p, q` the embedding
`pairEmbedding p q` of `Fin 2` gives the `GL₂` at `(p, q)`; the Weyl element of `GL₂` goes to
the permutation matrix of the transposition `(p q)`.

The module also records the elements of `GL₂` used in the rank-one computation: the root
element `u(a) = !![1, a; 0, 1]`, the torus `diag(x, x⁻¹)`, the Weyl element `w₀` and the
involution `!![-1, 0; a, 1]`, with the identities `t u(a) t⁻¹ = u(x² a)`,
`w₀⁻¹ t w₀ = t⁻¹`, `w₀⁻¹ u(a) w₀ = !![1, 0; a, 1]` and the factorization
`w₀⁻¹ u(a) = u(a⁻¹) diag(a, a⁻¹)⁻¹ !![-1, 0; a⁻¹, 1]`; and the additivity of the entry
`(p, p + 1)` on upper unipotent matrices.
-/

set_option autoImplicit false

open Matrix

namespace Langlands.GeneralLinear

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- The coordinates of `Fin n` split into the image of `ι` and its complement. -/
def blockEquiv (ι : β ↪ Fin n) : β ⊕ {i : Fin n // i ∉ Set.range ι} ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range ι))

omit [DecidableEq β] in
theorem blockEquiv_symm_apply_range (ι : β ↪ Fin n) (a : β) :
    (blockEquiv ι).symm (ι a) = Sum.inl a := by
  rw [Equiv.symm_apply_eq]
  rfl

omit [DecidableEq β] in
theorem blockEquiv_symm_apply_compl (ι : β ↪ Fin n) {i : Fin n} (hi : i ∉ Set.range ι) :
    (blockEquiv ι).symm i = Sum.inr ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- A matrix on the coordinates `ι`, extended by the identity. -/
def blockMatrixHom (ι : β ↪ Fin n) : Matrix β β R →* Matrix (Fin n) (Fin n) R where
  toFun A := (fromBlocks A 0 0 1).submatrix (blockEquiv ι).symm (blockEquiv ι).symm
  map_one' := by
    rw [fromBlocks_one, submatrix_one_equiv]
  map_mul' A B := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp

/-- The block embedding of the general linear group on the coordinates `ι`. -/
def blockEmbed (ι : β ↪ Fin n) : GL β R →* GL (Fin n) R := Units.map (blockMatrixHom ι)

theorem blockEmbed_apply_range (ι : β ↪ Fin n) (A : GL β R) (a b : β) :
    (blockEmbed ι A).val (ι a) (ι b) = A.val a b := by
  change (fromBlocks A.val 0 0 1).submatrix (blockEquiv ι).symm (blockEquiv ι).symm
    (ι a) (ι b) = _
  rw [submatrix_apply, blockEquiv_symm_apply_range, blockEquiv_symm_apply_range,
    fromBlocks_apply₁₁]

theorem blockEmbed_apply_left (ι : β ↪ Fin n) (A : GL β R) {i : Fin n}
    (hi : i ∉ Set.range ι) (j : Fin n) :
    (blockEmbed ι A).val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  change (fromBlocks A.val 0 0 1).submatrix (blockEquiv ι).symm (blockEquiv ι).symm i j = _
  rw [submatrix_apply, blockEquiv_symm_apply_compl ι hi]
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨b, rfl⟩ := hj
    rw [blockEquiv_symm_apply_range, fromBlocks_apply₂₁, Matrix.zero_apply,
      one_apply_ne (fun h => hi ⟨b, h.symm⟩)]
  · rw [blockEquiv_symm_apply_compl ι hj, fromBlocks_apply₂₂]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, one_apply_eq]
    · rw [one_apply_ne (fun h => hij (congrArg Subtype.val h)), one_apply_ne hij]

theorem blockEmbed_apply_right (ι : β ↪ Fin n) (A : GL β R) (i : Fin n) {j : Fin n}
    (hj : j ∉ Set.range ι) :
    (blockEmbed ι A).val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hi
    change (fromBlocks A.val 0 0 1).submatrix (blockEquiv ι).symm (blockEquiv ι).symm
      (ι a) j = _
    rw [submatrix_apply, blockEquiv_symm_apply_range, blockEquiv_symm_apply_compl ι hj,
      fromBlocks_apply₁₂, Matrix.zero_apply, one_apply_ne (fun h => hj ⟨a, h⟩)]
  · exact blockEmbed_apply_left ι A hi j

/-- Entries of a block embedding: the block entries on the image, the identity elsewhere. -/
theorem blockEmbed_entry_cases (ι : β ↪ Fin n) (A : GL β R) (i j : Fin n) :
    (∃ a b, i = ι a ∧ j = ι b ∧ (blockEmbed ι A).val i j = A.val a b) ∨
      (blockEmbed ι A).val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  by_cases hi : i ∈ Set.range ι
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      exact Or.inl ⟨a, b, rfl, rfl, blockEmbed_apply_range ι A a b⟩
    · exact Or.inr (blockEmbed_apply_right ι A i hj)
  · exact Or.inr (blockEmbed_apply_left ι A hi j)

section Order

variable [LinearOrder β]

theorem blockEmbed_mem_upperUnipotent {ι : β ↪ Fin n} (hι : StrictMono ι) {A : GL β R}
    (hA : ∀ a b, b < a → A.val a b = 0) (hA' : ∀ a, A.val a a = 1) :
    blockEmbed ι A ∈ upperUnipotent n R := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rcases blockEmbed_entry_cases ι A i j with ⟨a, b, rfl, rfl, h⟩ | h
    · rw [h]
      exact hA a b (hι.lt_iff_lt.mp hji)
    · rw [h, one_apply_ne hji.ne']
  · rcases blockEmbed_entry_cases ι A i i with ⟨a, b, rfl, hb, h⟩ | h
    · obtain rfl : a = b := ι.injective hb
      rw [h, hA' a]
    · rw [h, one_apply_eq]

theorem blockEmbed_mem_lowerUnipotent {ι : β ↪ Fin n} (hι : StrictMono ι) {A : GL β R}
    (hA : ∀ a b, a < b → A.val a b = 0) (hA' : ∀ a, A.val a a = 1) :
    blockEmbed ι A ∈ lowerUnipotent n R := by
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rcases blockEmbed_entry_cases ι A i j with ⟨a, b, rfl, rfl, h⟩ | h
    · rw [h]
      exact hA a b (hι.lt_iff_lt.mp hij)
    · rw [h, one_apply_ne hij.ne]
  · rcases blockEmbed_entry_cases ι A i i with ⟨a, b, rfl, hb, h⟩ | h
    · obtain rfl : a = b := ι.injective hb
      rw [h, hA' a]
    · rw [h, one_apply_eq]

end Order

theorem blockEmbed_isDiag (ι : β ↪ Fin n) {A : GL β R} (hA : A.val.IsDiag) :
    (blockEmbed ι A).val.IsDiag := by
  intro i j hij
  rcases blockEmbed_entry_cases ι A i j with ⟨a, b, rfl, rfl, h⟩ | h
  · rw [h]
    exact hA (fun e => hij (congrArg ι e))
  · rw [h, one_apply_ne hij]

theorem blockEmbed_mem_integralMatrices {L : Type*} [Field L] [ValuativeRel L]
    (ι : β ↪ Fin n) {A : GL β L}
    (hA : ∀ a b, A.val a b ∈ (ValuativeRel.valuation L).integer)
    (hA' : ∀ a b, (A⁻¹).val a b ∈ (ValuativeRel.valuation L).integer) :
    blockEmbed ι A ∈ BaseChange.Unitary.integralMatrices L n := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  have h01 (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) L) i j ∈
      (ValuativeRel.valuation L).integer := by
    by_cases hij : i = j
    · rw [hij, one_apply_eq]
      exact Subring.one_mem _
    · rw [one_apply_ne hij]
      exact Subring.zero_mem _
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases blockEmbed_entry_cases ι A i j with ⟨a, b, -, -, h⟩ | h
    · rw [h]
      exact hA a b
    · rw [h]
      exact h01 i j
  · rw [← map_inv]
    rcases blockEmbed_entry_cases ι A⁻¹ i j with ⟨a, b, -, -, h⟩ | h
    · rw [h]
      exact hA' a b
    · rw [h]
      exact h01 i j

/-- The embedding of `Fin 2` onto two distinct coordinates. -/
def pairEmbedding (p q : Fin n) (h : p ≠ q) : Fin 2 ↪ Fin n :=
  ⟨![p, q], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp]
theorem pairEmbedding_zero (p q : Fin n) (h : p ≠ q) : pairEmbedding p q h 0 = p := rfl

@[simp]
theorem pairEmbedding_one (p q : Fin n) (h : p ≠ q) : pairEmbedding p q h 1 = q := rfl

theorem pairEmbedding_strictMono {p q : Fin n} (h : p < q) :
    StrictMono (pairEmbedding p q h.ne) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [pairEmbedding]
  exact h

/-- For adjacent coordinates `p` and `q = p + 1`, the transposition `swap p q` preserves the
order of every pair `i < j` other than `(p, q)`. -/
theorem swap_lt_swap_of_adjacent {p q : Fin n} (hpq : q.val = p.val + 1) {i j : Fin n}
    (hij : i < j) (hne : ¬(i = p ∧ j = q)) : Equiv.swap p q i < Equiv.swap p q j := by
  rw [Fin.lt_def] at hij ⊢
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all [Fin.ext_iff] <;> omega

/-- The entry at adjacent coordinates `(p, p + 1)` is additive on upper unipotent matrices. -/
theorem upperUnipotent_mul_entry_adjacent {A B : GL (Fin n) R} (hA : A ∈ upperUnipotent n R)
    (hB : B ∈ upperUnipotent n R) {p q : Fin n} (hpq : q.val = p.val + 1) :
    (A * B).val p q = A.val p q + B.val p q := by
  rw [mem_upperUnipotent_iff] at hA hB
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add p q hpq']
  · have h1 : A.val p p = 1 := hA.2 p
    have h2 : B.val q q = 1 := hB.2 q
    rw [h1, h2, one_mul, mul_one, add_comm]
  · intro c _ hc
    rcases lt_or_gt_of_ne hc.1 with h | h
    · have : A.val p c = 0 := hA.1 p c h
      rw [this, zero_mul]
    · have hqc : q < c := by
        rw [Fin.lt_def] at h ⊢
        have : c.val ≠ q.val := fun e => hc.2 (Fin.ext e)
        omega
      have : B.val c q = 0 := hB.1 c q hqc
      rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The entry at adjacent coordinates `(p, p + 1)` of the inverse of an upper unipotent
matrix is the negative entry. -/
theorem upperUnipotent_inv_entry_adjacent {A : GL (Fin n) R} (hA : A ∈ upperUnipotent n R)
    {p q : Fin n} (hpq : q.val = p.val + 1) : (A⁻¹).val p q = -A.val p q := by
  have h := upperUnipotent_mul_entry_adjacent hA ((upperUnipotent n R).inv_mem hA) hpq
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
  rw [mul_inv_cancel, Units.val_one, one_apply_ne hpq'] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-! ### Elements of `GL₂` -/

/-- The upper root element `!![1, a; 0, 1]` of `GL₂`. -/
def upperRoot (a : R) : GL (Fin 2) R :=
  ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

theorem upperRoot_val (a : R) : (upperRoot a).val = !![1, a; 0, 1] := rfl

theorem upperRoot_add (a b : R) : upperRoot (a + b) = upperRoot a * upperRoot b := by
  apply Units.ext
  rw [Units.val_mul, upperRoot_val, upperRoot_val, upperRoot_val, mul_fin_two]
  simp [add_comm]

theorem upperRoot_zero : upperRoot (0 : R) = 1 := by
  apply Units.ext
  rw [upperRoot_val, Units.val_one, one_fin_two]

/-- The diagonal torus `x ↦ diag(x, x⁻¹)` of `SL₂`. -/
def torusTwo : Rˣ →* GL (Fin 2) R where
  toFun x := ⟨!![(x : R), 0; 0, ((x⁻¹ : Rˣ) : R)], !![((x⁻¹ : Rˣ) : R), 0; 0, (x : R)],
    by rw [mul_fin_two, one_fin_two]; simp, by rw [mul_fin_two, one_fin_two]; simp⟩
  map_one' := by
    apply Units.ext
    change !![((1 : Rˣ) : R), 0; 0, ((1⁻¹ : Rˣ) : R)] = 1
    rw [one_fin_two]
    simp
  map_mul' x y := by
    apply Units.ext
    change !![((x * y : Rˣ) : R), 0; 0, (((x * y)⁻¹ : Rˣ) : R)] =
      !![(x : R), 0; 0, ((x⁻¹ : Rˣ) : R)] * !![(y : R), 0; 0, ((y⁻¹ : Rˣ) : R)]
    rw [mul_fin_two, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_comm (y⁻¹ : Rˣ).val]
    simp

theorem torusTwo_val (x : Rˣ) :
    (torusTwo x).val = !![(x : R), 0; 0, ((x⁻¹ : Rˣ) : R)] := rfl

/-- The Weyl element of `GL₂`: the permutation matrix of the transposition `swap 0 1`. -/
def swapTwo : GL (Fin 2) R := permutation 2 R (Equiv.swap 0 1)

theorem swapTwo_val : (swapTwo : GL (Fin 2) R).val = !![0, 1; 1, 0] := by
  ext i j
  change permutation 2 R (Equiv.swap 0 1) i j = _
  rw [permutation_entry]
  fin_cases i <;> fin_cases j <;> simp

theorem swapTwo_inv : (swapTwo : GL (Fin 2) R)⁻¹ = swapTwo := by
  rw [swapTwo, permutation_inv, Equiv.swap_inv]

/-- The involution `!![-1, 0; a, 1]` of `GL₂`. -/
def lowerTwo (a : R) : GL (Fin 2) R :=
  ⟨!![-1, 0; a, 1], !![-1, 0; a, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

theorem lowerTwo_val (a : R) : (lowerTwo a).val = !![-1, 0; a, 1] := rfl

/-- Conjugating an upper root element by the torus scales it by the square. -/
theorem torusTwo_conj_upperRoot (x : Rˣ) (a : R) :
    torusTwo x * upperRoot a * (torusTwo x)⁻¹ = upperRoot ((x : R) ^ 2 * a) := by
  apply Units.ext
  rw [← map_inv, Units.val_mul, Units.val_mul, torusTwo_val, torusTwo_val, upperRoot_val,
    upperRoot_val, mul_fin_two, mul_fin_two]
  simp only [inv_inv, mul_zero, zero_mul, add_zero, zero_add, mul_one, Units.mul_inv,
    Units.inv_mul]
  rw [sq, mul_right_comm]

/-- The Weyl element inverts the torus. -/
theorem swapTwo_inv_conj_torusTwo (x : Rˣ) :
    swapTwo⁻¹ * torusTwo x * swapTwo = (torusTwo x)⁻¹ := by
  apply Units.ext
  rw [swapTwo_inv, ← map_inv, Units.val_mul, Units.val_mul, swapTwo_val, torusTwo_val,
    torusTwo_val, mul_fin_two, mul_fin_two]
  simp

/-- The rank-one Iwasawa factorization
`w⁻¹ !![1, a; 0, 1] = !![1, a⁻¹; 0, 1] · diag(a⁻¹, a) · !![-1, 0; a⁻¹, 1]` for `a ≠ 0`. -/
theorem swapTwo_inv_mul_upperRoot {L : Type*} [Field L] {a : L} (ha : a ≠ 0) :
    swapTwo⁻¹ * upperRoot a =
      upperRoot a⁻¹ * (torusTwo (Units.mk0 a ha))⁻¹ * lowerTwo a⁻¹ := by
  apply Units.ext
  rw [swapTwo_inv, ← map_inv, Units.val_mul, Units.val_mul, Units.val_mul, swapTwo_val,
    torusTwo_val, upperRoot_val, upperRoot_val, lowerTwo_val, mul_fin_two, mul_fin_two,
    mul_fin_two]
  simp [ha]

/-- The block embedding of the `GL₂` Weyl element on two coordinates is the permutation
matrix of their transposition. -/
theorem blockEmbed_swapTwo (p q : Fin n) (h : p ≠ q) :
    blockEmbed (pairEmbedding p q h) (swapTwo : GL (Fin 2) R) =
      permutation n R (Equiv.swap p q) := by
  apply Units.ext
  ext i j
  rw [permutation_entry]
  have hrange : ∀ k : Fin n, k ∉ Set.range (pairEmbedding p q h) → k ≠ p ∧ k ≠ q := by
    intro k hk
    exact ⟨fun e => hk ⟨0, e.symm⟩, fun e => hk ⟨1, e.symm⟩⟩
  by_cases hi : i ∈ Set.range (pairEmbedding p q h)
  · by_cases hj : j ∈ Set.range (pairEmbedding p q h)
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [blockEmbed_apply_range, swapTwo_val]
      fin_cases a <;> fin_cases b <;> simp [h, h.symm]
    · have hij : i ≠ j := fun e' => hj (e' ▸ hi)
      obtain ⟨hjp, hjq⟩ := hrange j hj
      rw [blockEmbed_apply_right _ _ i hj, Equiv.swap_apply_of_ne_of_ne hjp hjq,
        one_apply_ne hij]
      simp [Ne.symm hij]
  · obtain ⟨hip, hiq⟩ := hrange i hi
    rw [blockEmbed_apply_left _ _ hi j]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, Equiv.swap_apply_of_ne_of_ne hip hiq]
      simp
    · rw [one_apply_ne hij]
      have : Equiv.swap p q j ≠ i := by
        intro e'
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hip hiq] at e'
        exact hij e'.symm
      simp [this]

theorem torusTwo_isDiag (x : Rˣ) : (torusTwo x).val.IsDiag := by
  intro i j hij
  rw [torusTwo_val]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Conjugating an upper root element by the Weyl element gives the lower root element. -/
theorem swapTwo_conj_upperRoot_val (a : R) :
    (swapTwo⁻¹ * upperRoot a * swapTwo : GL (Fin 2) R).val = !![1, 0; a, 1] := by
  rw [swapTwo_inv, Units.val_mul, Units.val_mul, swapTwo_val, upperRoot_val, mul_fin_two,
    mul_fin_two]
  simp

theorem upperRoot_inv_val (a : R) : ((upperRoot a)⁻¹ : GL (Fin 2) R).val = !![1, -a; 0, 1] :=
  rfl

theorem lowerTwo_inv_val (a : R) : ((lowerTwo a)⁻¹ : GL (Fin 2) R).val = !![-1, 0; a, 1] :=
  rfl

section Topology

variable [TopologicalSpace R]

theorem continuous_blockMatrixHom (ι : β ↪ Fin n) :
    Continuous (blockMatrixHom (R := R) ι) := by
  change Continuous fun A : Matrix β β R =>
    (fromBlocks A 0 0 1).submatrix (blockEquiv ι).symm (blockEquiv ι).symm
  exact (continuous_id.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_submatrix _ _

/-- The block embedding is continuous. -/
theorem continuous_blockEmbed (ι : β ↪ Fin n) : Continuous (blockEmbed (R := R) ι) := by
  rw [Units.continuous_iff]
  exact ⟨(continuous_blockMatrixHom ι).comp Units.continuous_val,
    (continuous_blockMatrixHom ι).comp Units.continuous_coe_inv⟩

/-- The upper root element depends continuously on its parameter. -/
theorem continuous_upperRoot [IsTopologicalRing R] : Continuous (upperRoot : R → GL (Fin 2) R) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j => ?_
    change Continuous fun a : R => (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) R) i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    change Continuous fun a : R => (!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) R) i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

end Topology

end

end Langlands.GeneralLinear
