import Langlands.Representation.NormalizedIntertwining.Basic

/-! # Signed Weyl representatives for block permutations

The diagonal signs of a block reordering are constant on each block.
Consequently conjugation reorders the factors of the embedded Levi. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The sign at coordinate `i` in the diagonal factor of a Tits lift. -/
def titsDiagonalEntry (F : PadicField.{uF} p) (τ : Equiv.Perm (Fin n)) (i : Fin n) : F.Carrier :=
  (-1) ^ titsExponent τ i

@[simp]
theorem titsDiagonalEntry_mul_self (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    titsDiagonalEntry F τ i * titsDiagonalEntry F τ i = 1 := by
  simp [titsDiagonalEntry, ← mul_pow]

private theorem index_lt_index_iff (B : BlockShape n) {i j : Fin B.length} (hij : i ≠ j)
    (a : Fin (B.size i)) (b : Fin (B.size j)) :
    B.index i a < B.index j b ↔ i < j := by
  constructor
  · intro h
    have h' := Geometric.blockIndex_monotone B h.le
    simp only [Geometric.blockIndex_index] at h'
    exact lt_of_le_of_ne h' hij
  · intro h
    by_contra! h'
    have h'' := Geometric.blockIndex_monotone B h'
    simp only [Geometric.blockIndex_index] at h''
    exact h.not_ge h''

/-- The coordinate inversions counted by the Tits exponent are independent
of the position inside a block. -/
theorem titsExponent_blockPermutation_index_eq (B : BlockShape n)
    (e : Equiv.Perm (Fin B.length)) (i : Fin B.length) (a b : Fin (B.size (e i))) :
    titsExponent (B.blockPermutation e) (B.index (e i) a) =
      titsExponent (B.blockPermutation e) (B.index (e i) b) := by
  unfold titsExponent
  congr 1
  ext k
  obtain ⟨⟨j, x⟩, rfl⟩ := B.indexEquiv.surjective k
  obtain ⟨l, rfl⟩ := e.surjective j
  change B.index (e l) x ∈ _ ↔ B.index (e l) x ∈ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BlockShape.blockPermutation_index]
  by_cases h : i = l
  · subst l
    simp only [(Geometric.index_strictMono B (e i)).lt_iff_lt]
    exact ⟨fun h => (h.1.asymm
        ((Geometric.index_strictMono (B.permute e) i).lt_iff_lt.mp h.2)).elim,
      fun h => (h.1.asymm
        ((Geometric.index_strictMono (B.permute e) i).lt_iff_lt.mp h.2)).elim⟩
  · have hli : l ≠ i := Ne.symm h
    have h' := index_lt_index_iff (B.permute e) (a := x) (b := a) hli
    have h'' := index_lt_index_iff (B.permute e) (a := x) (b := b) hli
    rw [index_lt_index_iff B (e.injective.ne h), index_lt_index_iff B (e.injective.ne h)]
    exact and_congr Iff.rfl (h'.trans h''.symm)

/-- Conjugation by a Tits lift reindexes a matrix and multiplies each entry
by the two signs at its original row and column. -/
theorem titsLift_conj_entry (τ : Equiv.Perm (Fin n)) (g : GeneralLinear n F.Carrier)
    (i j : Fin n) :
    (titsLift F τ * g * (titsLift F τ)⁻¹) (τ i) (τ j) =
      titsDiagonalEntry F τ i * g i j * titsDiagonalEntry F τ j := by
  have h : titsLift F τ * g * (titsLift F τ)⁻¹ =
      permutation n F.Carrier τ * (titsSign F τ * g * (titsSign F τ)⁻¹) *
        (permutation n F.Carrier τ)⁻¹ := by
    unfold titsLift
    group
  rw [h, permutation_conjugate_entry]
  change (titsSign F τ * g * (titsSign F τ)⁻¹) (τ.symm (τ i)) (τ.symm (τ j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change ((Matrix.diagonal (titsDiagonalEntry F τ) * g.val) *
    Matrix.diagonal (titsDiagonalEntry F τ)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The signs cancel in every diagonal block, so Weyl conjugation permutes
the embedded Levi factors through the coordinate identification of each block. -/
theorem weylRepresentative_conj_leviEmbedding (B : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) (m : B.Levi F.Carrier) :
    weylRepresentative B σ * B.leviEmbedding F.Carrier m * (weylRepresentative B σ)⁻¹ =
      (permutedShape B σ).leviEmbedding F.Carrier (fun i => m (σ⁻¹ i)) := by
  let e := σ⁻¹
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := (B.permute e).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (B.permute e).indexEquiv.surjective y
  change (weylRepresentative (F := F) B σ * B.leviEmbedding F.Carrier m *
      (weylRepresentative (F := F) B σ)⁻¹ : GeneralLinear n F.Carrier)
      ((B.permute e).index i a) ((B.permute e).index j b) =
    (B.permute e).leviEmbedding F.Carrier (fun i => m (e i))
      ((B.permute e).index i a) ((B.permute e).index j b)
  refine (congrArg₂
    (fun r s => (weylRepresentative (F := F) B σ * B.leviEmbedding F.Carrier m *
      (weylRepresentative (F := F) B σ)⁻¹ : GeneralLinear n F.Carrier) r s)
    (B.blockPermutation_index e i a).symm (B.blockPermutation_index e j b).symm).trans ?_
  refine (titsLift_conj_entry (B.blockPermutation e) (B.leviEmbedding F.Carrier m)
    (B.index (e i) a) (B.index (e j) b)).trans ?_
  by_cases hij : i = j
  · subst j
    let s := titsDiagonalEntry F (B.blockPermutation e) (B.index (e i) a)
    let s' := titsDiagonalEntry F (B.blockPermutation e) (B.index (e i) b)
    have hs : s' = s :=
      congrArg (fun k : ℕ => (-1 : F.Carrier) ^ k)
        (titsExponent_blockPermutation_index_eq B e i b a)
    have hsq : s * s = 1 := titsDiagonalEntry_mul_self _ _
    calc
      _ = s * m (e i) a b * s' :=
        congrArg (fun z => s * z * s') (B.leviEmbedding_apply_same F.Carrier m (e i) a b)
      _ = m (e i) a b := by rw [hs, mul_right_comm, hsq, one_mul]
      _ = _ := ((B.permute e).leviEmbedding_apply_same F.Carrier (fun k => m (e k)) i a b).symm
  · let s := titsDiagonalEntry F (B.blockPermutation e) (B.index (e i) a)
    let s' := titsDiagonalEntry F (B.blockPermutation e) (B.index (e j) b)
    calc
      _ = s * 0 * s' := congrArg (fun z => s * z * s')
        (B.leviEmbedding_apply_ne F.Carrier m a b (e.injective.ne hij))
      _ = 0 := by rw [mul_zero, zero_mul]
      _ = _ := ((B.permute e).leviEmbedding_apply_ne F.Carrier (fun k => m (e k)) a b hij).symm

/-- Tits lifts belong to the integral subgroup for any subring of the scalar field. -/
theorem titsLift_mem_integralSubgroup (O : Subring F.Carrier) (τ : Equiv.Perm (Fin n)) :
    titsLift F τ ∈ GeneralLinearGroup.integralSubgroup (Fin n) O := by
  have hperm (ϖ : Equiv.Perm (Fin n)) (i j : Fin n) : permutation n F.Carrier ϖ i j ∈ O := by
    rw [permutation_entry]
    split <;> simp
  have hdiag (i j : Fin n) : Matrix.diagonal (titsDiagonalEntry F τ) i j ∈ O := by
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact O.pow_mem (O.neg_mem O.one_mem) _
    · rw [Matrix.diagonal_apply_ne _ h]
      exact O.zero_mem
  apply (GeneralLinearGroup.integralSubgroup (Fin n) O).mul_mem
  · exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ⟨hperm τ, by simpa only [permutation_inv] using hperm τ⁻¹⟩
  · exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨hdiag, hdiag⟩

/-- The block Weyl representative belongs to the compact integral subgroup. -/
theorem weylRepresentative_mem_maximalCompact (T : F.TopologicalData) (B : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative (F := F) B σ ∈ maximalCompact T n :=
  titsLift_mem_integralSubgroup T.Integers (B.blockPermutation σ⁻¹)

/-- Reordering the blocks by the inverse permutation restores the original shape. -/
theorem permutedShape_reverse (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    permutedShape (permutedShape B σ) σ⁻¹ = B := by
  cases B with
  | mk length size positive sum_eq =>
    simp [permutedShape, BlockShape.permute]
    funext i
    exact congrArg size (σ.symm_apply_apply i)

private theorem index_eq_of_shape_eq {A B : BlockShape n} (h : A = B)
    {i : Fin A.length} {j : Fin B.length} {a : Fin (A.size i)} {b : Fin (B.size j)}
    (hij : i.val = j.val) (hab : a.val = b.val) :
    A.index i a = B.index j b := by
  subst B
  obtain rfl : i = j := Fin.ext hij
  obtain rfl : a = b := Fin.ext hab
  rfl

/-- The coordinate permutation for the reverse reordering is the inverse
coordinate permutation. -/
theorem blockPermutation_permute_symm (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    (B.permute e).blockPermutation e.symm = (B.blockPermutation e).symm := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨j, a⟩, rfl⟩ := (B.permute e).indexEquiv.surjective k
  obtain ⟨i, rfl⟩ := e.symm.surjective j
  refine ((B.permute e).blockPermutation_index e.symm i a).trans ?_
  refine Eq.trans ?_ (B.blockPermutation_symm_index e (e.symm i) a).symm
  exact index_eq_of_shape_eq (permutedShape_reverse B e.symm)
    (congrArg Fin.val (e.apply_symm_apply i).symm) rfl

/-- The representative for the reverse reordering is the Tits lift of the
inverse coordinate permutation. -/
theorem weylRepresentative_reverse (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ =
      titsLift F (B.blockPermutation σ⁻¹).symm :=
  congrArg (titsLift F) (blockPermutation_permute_symm B σ⁻¹)

/-- The lift of the inverse permutation followed on the right by the original
lift is a diagonal matrix of signs. -/
theorem titsLift_symm_mul_val (τ : Equiv.Perm (Fin n)) :
    (titsLift F τ.symm * titsLift F τ).val = Matrix.diagonal
      (fun i => titsDiagonalEntry F τ.symm (τ i) * titsDiagonalEntry F τ i) := by
  have h : titsLift F τ.symm * titsLift F τ =
      (permutation n F.Carrier τ.symm * titsSign F τ.symm * permutation n F.Carrier τ) *
        titsSign F τ := by
    simp only [titsLift, mul_assoc]
  rw [h]
  ext i j
  change (((permutation n F.Carrier τ.symm * titsSign F τ.symm *
    permutation n F.Carrier τ).val) * Matrix.diagonal (titsDiagonalEntry F τ)) i j = _
  rw [Matrix.mul_diagonal]
  change (permutation n F.Carrier τ.symm * titsSign F τ.symm *
    permutation n F.Carrier τ : GeneralLinear n F.Carrier) i j * titsDiagonalEntry F τ j = _
  rw [mul_permutation_entry, permutation_mul_entry]
  change Matrix.diagonal (titsDiagonalEntry F τ.symm) (τ i) (τ j) *
    titsDiagonalEntry F τ j = _
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (τ.injective.ne hij)]

/-- The product of the lift of the inverse coordinate permutation with the
original lift squares to the identity. -/
theorem titsLift_symm_mul_self (τ : Equiv.Perm (Fin n)) :
    (titsLift F τ.symm * titsLift F τ) * (titsLift F τ.symm * titsLift F τ) = 1 := by
  apply Units.ext
  change (titsLift F τ.symm * titsLift F τ).val * (titsLift F τ.symm * titsLift F τ).val = 1
  rw [titsLift_symm_mul_val, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_mul_mul_comm, titsDiagonalEntry_mul_self, titsDiagonalEntry_mul_self, mul_one]

/-- The product of the reverse representative with the original representative
squares to the identity. -/
theorem weylRepresentative_reverse_mul_self (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    let w := weylRepresentative (F := F) B σ
    let w' := weylRepresentative (F := F) (permutedShape B σ) σ⁻¹
    (w' * w) * (w' * w) = 1 := by
  dsimp only
  rw [weylRepresentative_reverse]
  exact titsLift_symm_mul_self (B.blockPermutation σ⁻¹)

end Langlands.NormalizedIntertwining
