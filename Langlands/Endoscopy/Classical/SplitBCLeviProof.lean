import Langlands.Endoscopy.Classical.SplitBCLeviStatement

/-! # Proof of the flag and Levi descriptions for `Sp_{2n}` and `SO_{2n+1}` -/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks GenericIntertwining
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

namespace LeviBlocks

variable {b : Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-! ### The blocks of a set of cuts -/

theorem start_lt (k : c.ends) : c.start k < k := by
  have hk := (c.bounds k k.2).1
  unfold EvenOrthogonal.Cuts.start
  rw [Finset.sup_lt_iff (by simpa using hk)]
  intro e he
  exact (Finset.mem_filter.mp he).2

theorem le_start {k : c.ends} {e : ℕ} (he : e ∈ c.ends) (hek : e < k) : e ≤ c.start k :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨he, hek⟩)

theorem end_le_last {k : ℕ} (hk : k ∈ c.ends) : k ≤ c.last :=
  Finset.le_sup (f := id) hk

theorem width_eq (k : c.ends) : c.width k = k - c.start k := rfl

theorem filter_le_eq {k : c.ends} {x : ℕ} (h1 : c.start k ≤ x) (h2 : x < k) :
    c.ends.filter (· ≤ x) = c.ends.filter (· < (k : ℕ)) := by
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hex⟩
    exact ⟨he, by omega⟩
  · rintro ⟨he, hek⟩
    exact ⟨he, (le_start c he hek).trans h1⟩

/-- The label of the block ending at `k`. -/
def key (k : ℕ) : ℤ := ((c.ends.filter (· < k)).card : ℤ) - c.ends.card

theorem key_neg {k : ℕ} (hk : k ∈ c.ends) : key c k < 0 := by
  have : (c.ends.filter (· < k)).card < c.ends.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨k, hk, lt_irrefl k⟩)
  unfold key
  omega

theorem key_strictMono {k k' : ℕ} (hk : k ∈ c.ends) (h : k < k') : key c k < key c k' := by
  have : (c.ends.filter (· < k)).card < (c.ends.filter (· < k')).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩, by simp⟩
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.trans h⟩
  unfold key
  omega

theorem key_injective {k k' : ℕ} (hk : k ∈ c.ends) (hk' : k' ∈ c.ends)
    (h : key c k = key c k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h (key_strictMono c hk hlt).ne
  · exact heq
  · exact absurd h (key_strictMono c hk' hgt).ne'

theorem size_eq (b : Family) {l : ℕ} (hl : l ≤ n) : size b n = size b (n - l) + 2 * l := by
  cases b <;> simp only [size] <;> omega

theorem blockPos_val (k : c.ends) (i : Fin (c.width k)) :
    (blockPos b c k i : ℕ) = c.start k + i := rfl

theorem blockPos_lt_end (k : c.ends) (i : Fin (c.width k)) : (blockPos b c k i : ℕ) < k := by
  have h1 := start_lt c k
  have h2 : (i : ℕ) < (k : ℕ) - c.start k := i.2
  rw [blockPos_val]
  omega

theorem blockPos_lt_last (k : c.ends) (i : Fin (c.width k)) :
    (blockPos b c k i : ℕ) < c.last :=
  (blockPos_lt_end c k i).trans_le (end_le_last c k.2)

theorem middlePos_val (x : Index b (n - c.last)) : (middlePos b c x : ℕ) = c.last + x := rfl

theorem rev_val {N : ℕ} (x : Fin N) : (x.rev : ℕ) = N - 1 - x := by
  rw [Fin.val_rev]
  omega

theorem cutLabel_blockPos (k : c.ends) (i : Fin (c.width k)) :
    cutLabel b c (blockPos b c k i) = key c k := by
  rw [cutLabel, ite_eq_left_of_eq_true _ _ (eq_true (blockPos_lt_last c k i)),
    filter_le_eq c (by rw [blockPos_val]; omega) (blockPos_lt_end c k i)]
  rfl

theorem cutLabel_rev_blockPos (k : c.ends) (i : Fin (c.width k)) :
    cutLabel b c (blockPos b c k i).rev = -key c k := by
  rw [cutLabel_isSelfDual c, cutLabel_blockPos]

theorem cutLabel_middlePos (x : Index b (n - c.last)) : cutLabel b c (middlePos b c x) = 0 := by
  have hl := last_le c
  have hs := size_eq b hl
  have hx := x.2
  have h1 : ¬ ((middlePos b c x : ℕ) < c.last) := by rw [middlePos_val]; omega
  have h2 : ¬ (((middlePos b c x).rev : ℕ) < c.last) := by rw [rev_val, middlePos_val]; omega
  rw [cutLabel, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

theorem cutLabel_nonneg {x : Index b n} (h : c.last ≤ (x : ℕ)) : 0 ≤ cutLabel b c x := by
  have h1 : ¬ ((x : ℕ) < c.last) := by omega
  rw [cutLabel, ite_eq_right_of_eq_false _ _ (eq_false h1)]
  split_ifs
  · have := Finset.card_filter_le c.ends (· ≤ (x.rev : ℕ))
    omega
  · exact le_rfl

theorem exists_blockPos {x : Index b n} (hx : (x : ℕ) < c.last) :
    ∃ (k : c.ends) (i : Fin (c.width k)), blockPos b c k i = x := by
  have hne : c.ends.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro he
    simp [EvenOrthogonal.Cuts.last, he] at hx
  obtain ⟨l, hl, hll⟩ := Finset.exists_mem_eq_sup c.ends hne id
  have hT : (c.ends.filter fun e => (x : ℕ) < e).Nonempty :=
    ⟨l, Finset.mem_filter.mpr ⟨hl, by
      have : c.last = l := hll
      omega⟩⟩
  set k := (c.ends.filter fun e => (x : ℕ) < e).min' hT with hk
  have hkT := Finset.min'_mem _ hT
  rw [← hk, Finset.mem_filter] at hkT
  have hstart : c.start ⟨k, hkT.1⟩ ≤ x := by
    apply Finset.sup_le
    intro e he
    rw [Finset.mem_filter] at he
    by_contra hxe
    have hxe' : (x : ℕ) < e := by simp only [id] at hxe; omega
    have hmin : k ≤ e := Finset.min'_le _ e (Finset.mem_filter.mpr ⟨he.1, hxe'⟩)
    have hek : e < k := he.2
    omega
  refine ⟨⟨k, hkT.1⟩, ⟨x - c.start ⟨k, hkT.1⟩, by rw [width_eq]; simp only; omega⟩, ?_⟩
  apply Fin.ext
  rw [blockPos_val]
  simp only
  omega

/-! ### Coordinates adapted to the Levi decomposition -/

/-- The coordinates of the general linear blocks. -/
abbrev Cell := Σ k : c.ends, Fin (c.width k)

variable (b) in
/-- The coordinates of the Levi decomposition: blocks, the smaller group and the dual
blocks. -/
abbrev Coord := Cell c ⊕ (Index b (n - c.last) ⊕ Cell c)

/-- The position of a Levi coordinate. -/
def cellPos : Coord b c → Index b n
  | .inl s => blockPos b c s.1 s.2
  | .inr (.inl x) => middlePos b c x
  | .inr (.inr s) => (blockPos b c s.1 s.2).rev

theorem blockPos_injective {s s' : Cell c} (h : blockPos b c s.1 s.2 = blockPos b c s'.1 s'.2) :
    s = s' := by
  obtain ⟨k, i⟩ := s
  obtain ⟨k', i'⟩ := s'
  have hk : k = k' := Subtype.ext (key_injective c k.2 k'.2 (by
    rw [← cutLabel_blockPos (b := b) c k i, ← cutLabel_blockPos (b := b) c k' i', h]))
  subst hk
  have h' : c.start k + (i : ℕ) = c.start k + i' := congrArg Fin.val h
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel h')))

theorem cellPos_injective : Function.Injective (cellPos (b := b) c) := by
  have hl := last_le c
  have hs := size_eq b hl
  intro u v h
  have hv := congrArg Fin.val h
  rcases u with s | x | s <;> rcases v with s' | y | s' <;>
    simp only [cellPos, rev_val, middlePos_val] at h hv
  · rw [blockPos_injective c h]
  · have := blockPos_lt_last (b := b) c s.1 s.2
    omega
  · have := blockPos_lt_last (b := b) c s.1 s.2
    have := blockPos_lt_last (b := b) c s'.1 s'.2
    omega
  · have := blockPos_lt_last (b := b) c s'.1 s'.2
    omega
  · rw [Fin.ext (by omega : (x : ℕ) = y)]
  · have := blockPos_lt_last (b := b) c s'.1 s'.2
    have := x.2
    omega
  · have := blockPos_lt_last (b := b) c s.1 s.2
    have := blockPos_lt_last (b := b) c s'.1 s'.2
    omega
  · have := blockPos_lt_last (b := b) c s.1 s.2
    have := y.2
    omega
  · rw [blockPos_injective c (Fin.rev_injective h)]

theorem cellPos_surjective : Function.Surjective (cellPos (b := b) c) := by
  have hl := last_le c
  have hs := size_eq b hl
  intro x
  by_cases hx : (x : ℕ) < c.last
  · obtain ⟨k, i, hki⟩ := exists_blockPos c hx
    exact ⟨.inl ⟨k, i⟩, hki⟩
  by_cases hr : (x.rev : ℕ) < c.last
  · obtain ⟨k, i, hki⟩ := exists_blockPos c hr
    exact ⟨.inr (.inr ⟨k, i⟩), by simp only [cellPos, hki, Fin.rev_rev]⟩
  · rw [rev_val] at hr
    refine ⟨.inr (.inl ⟨x - c.last, by omega⟩), Fin.ext ?_⟩
    simp only [cellPos, middlePos_val]
    omega

/-- The Levi coordinates as an equivalence. -/
def cellEquiv : Coord b c ≃ Index b n :=
  Equiv.ofBijective (cellPos c) ⟨cellPos_injective c, cellPos_surjective c⟩

theorem cellEquiv_apply (u : Coord b c) : cellEquiv c u = cellPos c u := rfl

theorem cellEquiv_symm_cellPos (u : Coord b c) : (cellEquiv c).symm (cellPos c u) = u :=
  (cellEquiv c).symm_apply_apply u

/-- The reflection `x ↦ x.rev` in Levi coordinates. -/
def cellSwap : Coord b c → Coord b c
  | .inl s => .inr (.inr s)
  | .inr (.inl x) => .inr (.inl x.rev)
  | .inr (.inr s) => .inl s

theorem cellPos_swap (u : Coord b c) : cellPos c (cellSwap c u) = (cellPos c u).rev := by
  rcases u with s | x | s
  · rfl
  · have hl := last_le c
    have hs := size_eq b hl
    have := x.2
    apply Fin.ext
    simp only [cellSwap, cellPos, rev_val, middlePos_val]
    omega
  · simp [cellSwap, cellPos]

theorem cutLabel_cellPos_inl (s : Cell c) : cutLabel b c (cellPos c (.inl s)) = key c s.1 :=
  cutLabel_blockPos c s.1 s.2

theorem cutLabel_cellPos_mid (x : Index b (n - c.last)) :
    cutLabel b c (cellPos c (.inr (.inl x))) = 0 :=
  cutLabel_middlePos c x

theorem cutLabel_cellPos_inr (s : Cell c) :
    cutLabel b c (cellPos c (.inr (.inr s))) = -key c s.1 :=
  cutLabel_rev_blockPos c s.1 s.2

variable (F : Type u) [Field F]

theorem gramSign_blockPos (k : c.ends) (i : Fin (c.width k)) :
    gramSign b n F (blockPos b c k i) = 1 :=
  gramSign_of_lt ((blockPos_lt_last c k i).trans_le (last_le c))

theorem gramSign_rev_blockPos (k : c.ends) (i : Fin (c.width k)) :
    gramSign b n F (blockPos b c k i).rev = if b = .sp then -1 else 1 := by
  apply gramSign_of_le
  have := blockPos_lt_last (b := b) c k i
  have := two_mul_le_size b n
  have := last_le c
  rw [rev_val]
  omega

theorem gramSign_middlePos (x : Index b (n - c.last)) :
    gramSign b n F (middlePos b c x) = gramSign b (n - c.last) F x := by
  have hl := last_le c
  have h : (n ≤ (middlePos b c x : ℕ)) ↔ (n - c.last ≤ (x : ℕ)) := by
    rw [middlePos_val]
    omega
  unfold gramSign
  simp only [h]

/-! ### Labels of the Levi coordinates -/

/-- The label of a Levi coordinate. -/
def coordLabel : Coord b c → ℤ
  | .inl s => key c s.1
  | .inr (.inl _) => 0
  | .inr (.inr s) => -key c s.1

theorem cutLabel_cellPos (u : Coord b c) : cutLabel b c (cellPos c u) = coordLabel c u := by
  rcases u with s | x | s
  · exact cutLabel_cellPos_inl c s
  · exact cutLabel_cellPos_mid c x
  · exact cutLabel_cellPos_inr c s

theorem blockPos_injective' (k : c.ends) : Function.Injective (blockPos b c k) := by
  intro i j h
  have h' : c.start k + (i : ℕ) = c.start k + j := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel h')

theorem middlePos_injective : Function.Injective (middlePos b c) := by
  intro x y h
  have h' : c.last + (x : ℕ) = c.last + y := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel h')

theorem exists_blockPos_of_cutLabel {k : c.ends} {x : Index b n}
    (hx : cutLabel b c x = key c k) : ∃ i, blockPos b c k i = x := by
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  rw [cutLabel_cellPos] at hx
  have hk := key_neg c k.2
  rcases u with ⟨k', i⟩ | y | ⟨k', i⟩
  · have : k' = k := Subtype.ext (key_injective c k'.2 k.2 hx)
    subst this
    exact ⟨i, rfl⟩
  · simp only [coordLabel] at hx
    omega
  · have := key_neg c k'.2
    simp only [coordLabel] at hx
    omega

theorem exists_middlePos_of_cutLabel {x : Index b n} (hx : cutLabel b c x = 0) :
    ∃ y, middlePos b c y = x := by
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  rw [cutLabel_cellPos] at hx
  rcases u with ⟨k', i⟩ | y | ⟨k', i⟩
  · have := key_neg c k'.2
    simp only [coordLabel] at hx
    omega
  · exact ⟨y, rfl⟩
  · have := key_neg c k'.2
    simp only [coordLabel] at hx
    omega

/-! ### Diagonal blocks of block diagonal matrices -/

variable {F}

variable (b) in
/-- The diagonal block of the cut `k` of a matrix. -/
def blockMat (X : Matrix (Index b n) (Index b n) F) (k : c.ends) :
    Matrix (Fin (c.width k)) (Fin (c.width k)) F :=
  X.submatrix (blockPos b c k) (blockPos b c k)

variable (b) in
/-- The diagonal block of a matrix in the coordinates of the smaller group. -/
def midMat (X : Matrix (Index b n) (Index b n) F) :
    Matrix (Index b (n - c.last)) (Index b (n - c.last)) F :=
  X.submatrix (middlePos b c) (middlePos b c)

theorem blockMat_mul {X : Matrix (Index b n) (Index b n) F}
    (hX : IsBlockDiagonal (cutLabel b c) X) (Y : Matrix (Index b n) (Index b n) F) (k : c.ends) :
    blockMat b c (X * Y) k = blockMat b c X k * blockMat b c Y k := by
  ext i j
  simp only [blockMat, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (blockPos b c k) (blockPos_injective' c k)
  · intro x hx
    rw [hX (blockPos b c k i) x fun h => hx (exists_blockPos_of_cutLabel c
      (h.symm.trans (cutLabel_blockPos c k i))), zero_mul]
  · intro i'
    rfl

theorem midMat_mul {X : Matrix (Index b n) (Index b n) F}
    (hX : IsBlockDiagonal (cutLabel b c) X) (Y : Matrix (Index b n) (Index b n) F) :
    midMat b c (X * Y) = midMat b c X * midMat b c Y := by
  ext i j
  simp only [midMat, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (middlePos b c) (middlePos_injective c)
  · intro x hx
    rw [hX (middlePos b c i) x fun h => hx (exists_middlePos_of_cutLabel c
      (h.symm.trans (cutLabel_middlePos c i))), zero_mul]
  · intro i'
    rfl

theorem blockMat_one (k : c.ends) : blockMat b c (1 : Matrix (Index b n) (Index b n) F) k = 1 :=
  Matrix.submatrix_one _ (blockPos_injective' c k)

theorem midMat_one : midMat b c (1 : Matrix (Index b n) (Index b n) F) = 1 :=
  Matrix.submatrix_one _ (middlePos_injective c)

/-! ### The Levi matrices -/

/-- The block diagonal matrix of a family of blocks, in the cell coordinates. -/
def cellMatrix (a : c.Blocks F) : Matrix (Cell c) (Cell c) F :=
  Matrix.blockDiagonal' fun k => (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) F)

theorem cellMatrix_apply_eq (a : c.Blocks F) (k : c.ends) (i j : Fin (c.width k)) :
    cellMatrix c a ⟨k, i⟩ ⟨k, j⟩ = (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) F) i j :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem cellMatrix_apply_ne (a : c.Blocks F) {s t : Cell c} (h : s.1 ≠ t.1) :
    cellMatrix c a s t = 0 := by
  obtain ⟨k, i⟩ := s
  obtain ⟨k', j⟩ := t
  exact Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem cellMatrix_mul (a a' : c.Blocks F) :
    cellMatrix c (a * a') = cellMatrix c a * cellMatrix c a' := by
  rw [cellMatrix, cellMatrix, cellMatrix, ← Matrix.blockDiagonal'_mul]
  rfl

theorem cellMatrix_one : cellMatrix c (1 : c.Blocks F) = 1 := by
  rw [cellMatrix, ← Matrix.blockDiagonal'_one]
  rfl

variable (b) in
/-- The Levi matrix in the Levi coordinates: the blocks, the smaller group and the inverse
transposed blocks. -/
def coordMatrix (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    Matrix (Coord b c) (Coord b c) F :=
  Matrix.fromBlocks (cellMatrix c a) 0 0
    (Matrix.fromBlocks (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) F) 0 0
      (cellMatrix c a⁻¹)ᵀ)

theorem coordMatrix_inl (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s t : Cell c) : coordMatrix b c a h (.inl s) (.inl t) = cellMatrix c a s t := rfl

theorem coordMatrix_mid (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (x y : Index b (n - c.last)) :
    coordMatrix b c a h (.inr (.inl x)) (.inr (.inl y)) =
      (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) F) x y := rfl

theorem coordMatrix_inr (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (s t : Cell c) : coordMatrix b c a h (.inr (.inr s)) (.inr (.inr t)) = cellMatrix c a⁻¹ t s :=
  rfl

theorem coordMatrix_eq_zero (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    {u v : Coord b c} (huv : coordLabel c u ≠ coordLabel c v) : coordMatrix b c a h u v = 0 := by
  rcases u with s | x | s <;> rcases v with t | y | t <;> simp only [coordLabel] at huv
  · exact cellMatrix_apply_ne c a fun he => huv (by rw [he])
  · rfl
  · rfl
  · rfl
  · exact absurd rfl huv
  · rfl
  · rfl
  · rfl
  · exact cellMatrix_apply_ne c a⁻¹ fun he => huv (by rw [he])

theorem coordMatrix_mul (a a' : c.Blocks F) (h h' : GeneralLinear (size b (n - c.last)) F) :
    coordMatrix b c (a * a') (h * h') = coordMatrix b c a h * coordMatrix b c a' h' := by
  simp only [coordMatrix, Matrix.fromBlocks_multiply, mul_inv_rev, cellMatrix_mul,
    Matrix.transpose_mul, Units.val_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem coordMatrix_one :
    coordMatrix b c (1 : c.Blocks F) (1 : GeneralLinear (size b (n - c.last)) F) = 1 := by
  simp only [coordMatrix, inv_one, cellMatrix_one, Units.val_one, Matrix.transpose_one,
    Matrix.fromBlocks_one]

variable (b F) in
/-- The Levi matrices in the Levi coordinates, as a monoid homomorphism. -/
def coordHom :
    c.Blocks F × GeneralLinear (size b (n - c.last)) F →* Matrix (Coord b c) (Coord b c) F where
  toFun p := coordMatrix b c p.1 p.2
  map_one' := coordMatrix_one c
  map_mul' p q := coordMatrix_mul c p.1 q.1 p.2 q.2

variable (b F) in
/-- The embedding of `∏_k GL_{width k} × GL_{size b (n - c.last)}` as block matrices. -/
def leviHom :
    c.Blocks F × GeneralLinear (size b (n - c.last)) F →* GeneralLinear (size b n) F :=
  (Units.map (Matrix.reindexAlgEquiv F F (cellEquiv c)).toRingEquiv.toMonoidHom).comp
    (coordHom b c F).toHomUnits

theorem coe_leviHom (p : c.Blocks F × GeneralLinear (size b (n - c.last)) F) :
    (leviHom b c F p : Matrix (Index b n) (Index b n) F) =
      Matrix.reindex (cellEquiv c) (cellEquiv c) (coordMatrix b c p.1 p.2) := rfl

theorem leviHom_apply (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (u v : Coord b c) :
    (leviHom b c F (a, h) : Matrix (Index b n) (Index b n) F) (cellPos c u) (cellPos c v) =
      coordMatrix b c a h u v := by
  rw [coe_leviHom, Matrix.reindex_apply, Matrix.submatrix_apply, ← cellEquiv_apply,
    ← cellEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem leviHom_blockPos (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (k : c.ends) (i j : Fin (c.width k)) :
    (leviHom b c F (a, h) : Matrix (Index b n) (Index b n) F) (blockPos b c k i)
        (blockPos b c k j) = (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) F) i j :=
  (leviHom_apply c a h (.inl ⟨k, i⟩) (.inl ⟨k, j⟩)).trans (cellMatrix_apply_eq c a k i j)

theorem leviHom_middlePos (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (x y : Index b (n - c.last)) :
    (leviHom b c F (a, h) : Matrix (Index b n) (Index b n) F) (middlePos b c x)
        (middlePos b c y) = (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) F) x y :=
  leviHom_apply c a h (.inr (.inl x)) (.inr (.inl y))

theorem leviHom_injective : Function.Injective (leviHom b c F) := by
  rintro ⟨a, h⟩ ⟨a', h'⟩ he
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Units.ext (Matrix.ext fun x y => ?_))
  · rw [← leviHom_blockPos c a h, ← leviHom_blockPos c a' h', he]
  · rw [← leviHom_middlePos c a h, ← leviHom_middlePos c a' h', he]

theorem det_leviHom (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    (leviHom b c F (a, h) : Matrix (Index b n) (Index b n) F).det =
      (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) F).det := by
  rw [coe_leviHom, Matrix.det_reindex_self, coordMatrix, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, mul_left_comm, ← Matrix.det_mul,
    ← cellMatrix_mul, mul_inv_cancel, cellMatrix_one, Matrix.det_one, mul_one]

theorem leviHom_mem_leviSubgroup (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    leviHom b c F (a, h) ∈ (shape (cutLabel b c)).leviSubgroup F := by
  rw [mem_leviSubgroup_iff F (cutLabel_monotone c)]
  intro x y hxy
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  obtain ⟨v, rfl⟩ := cellPos_surjective c y
  rw [cutLabel_cellPos, cutLabel_cellPos] at hxy
  rw [leviHom_apply]
  exact coordMatrix_eq_zero c a h hxy

/-! ### The twisted involution on Levi matrices -/

omit [Field F] in
theorem inv_mul_mul_cancel [Field F] (e : Fˣ) (X : F) : ((e⁻¹ : Fˣ) : F) * X * e = X := by
  rw [mul_right_comm, Units.inv_mul, one_mul]

variable (b n) in
theorem twist_gramUnit_apply (g : GeneralLinear (size b n) F) (x y : Index b n) :
    (SelfDualBlocks.twist (gramUnit b n F) g : Matrix (Index b n) (Index b n) F) x y =
      (((gramSign b n F x.rev)⁻¹ : Fˣ) : F) *
        ((g⁻¹ : GeneralLinear (size b n) F) : Matrix (Index b n) (Index b n) F) y.rev x.rev *
          (gramSign b n F y.rev : F) := by
  rw [SelfDualBlocks.twist_apply, Units.val_mul, Units.val_mul, inverseTranspose_coe, Matrix.mul_apply,
    Finset.sum_eq_single y.rev (fun v _ hv => by simp [gramUnit, monomial_apply, hv]) (by simp),
    Matrix.mul_apply,
    Finset.sum_eq_single x.rev (fun u _ hu => by simp [gramUnit, monomial_inv_apply, hu])
      (by simp)]
  simp [gramUnit, monomial_apply, monomial_inv_apply]

theorem twist_leviHom (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    SelfDualBlocks.twist (gramUnit b n F) (leviHom b c F (a, h)) =
      leviHom b c F (a, SelfDualBlocks.twist (gramUnit b (n - c.last) F) h) := by
  ext x y
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  obtain ⟨v, rfl⟩ := cellPos_surjective c y
  rw [twist_gramUnit_apply, ← map_inv (leviHom b c F), Prod.inv_mk, ← cellPos_swap,
    ← cellPos_swap, leviHom_apply, leviHom_apply]
  rcases u with s | p | s <;> rcases v with t | q | t
  · simp only [cellSwap, cellPos, coordMatrix_inr, coordMatrix_inl, inv_inv,
      gramSign_rev_blockPos, inv_mul_mul_cancel]
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]
  · simp only [cellSwap, cellPos, coordMatrix_mid, gramSign_middlePos, twist_gramUnit_apply]
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]
  · simp [cellSwap, coordMatrix]
  · simp only [cellSwap, cellPos, coordMatrix_inr, coordMatrix_inl, gramSign_blockPos, inv_one,
      Units.val_one, one_mul, mul_one]

theorem leviHom_mem_points_iff (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F) :
    leviHom b c F (a, h) ∈ points b n F ↔ h ∈ points b (n - c.last) F := by
  rw [mem_points_iff, mem_points_iff, twist_leviHom, (leviHom_injective c).eq_iff]
  simp only [Prod.mk.injEq, true_and]
  refine and_congr Iff.rfl ?_
  unfold detCut
  split_ifs
  · simp only [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
      Units.val_one, det_leviHom]
  · simp

/-! ### The blocks of an element of the Levi subgroup -/

/-- The diagonal blocks of an invertible matrix which is block diagonal together with its
inverse. -/
def blockUnits (g : GeneralLinear (size b n) F)
    (hg : IsBlockDiagonal (cutLabel b c) (g : Matrix (Index b n) (Index b n) F))
    (hg' : IsBlockDiagonal (cutLabel b c)
      ((g⁻¹ : GeneralLinear (size b n) F) : Matrix (Index b n) (Index b n) F)) :
    c.Blocks F × GeneralLinear (size b (n - c.last)) F :=
  (fun k => ⟨blockMat b c g k, blockMat b c (g⁻¹ : GeneralLinear (size b n) F) k,
      by rw [← blockMat_mul c hg, Units.mul_inv, blockMat_one],
      by rw [← blockMat_mul c hg', Units.inv_mul, blockMat_one]⟩,
    ⟨midMat b c g, midMat b c (g⁻¹ : GeneralLinear (size b n) F),
      by rw [← midMat_mul c hg, Units.mul_inv, midMat_one],
      by rw [← midMat_mul c hg', Units.inv_mul, midMat_one]⟩)

theorem blockUnits_leviHom (a : c.Blocks F) (h : GeneralLinear (size b (n - c.last)) F)
    (hg hg') : blockUnits c (leviHom b c F (a, h)) hg hg' = (a, h) := by
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Units.ext (Matrix.ext fun x y => ?_))
  · exact leviHom_blockPos c a h k i j
  · exact leviHom_middlePos c a h x y

theorem leviHom_blockUnits (g : GeneralLinear (size b n) F) (hg hg')
    (hp : g ∈ points b n F) : leviHom b c F (blockUnits c g hg hg') = g := by
  have ht := ((mem_points_iff g).mp hp).1
  ext x y
  obtain ⟨u, rfl⟩ := cellPos_surjective c x
  obtain ⟨v, rfl⟩ := cellPos_surjective c y
  rw [leviHom_apply]
  by_cases huv : coordLabel c u = coordLabel c v
  swap
  · rw [coordMatrix_eq_zero c _ _ huv, hg _ _ (by rwa [cutLabel_cellPos, cutLabel_cellPos])]
  rcases u with ⟨k, i⟩ | p | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | q | ⟨k', j⟩ <;>
    simp only [coordLabel] at huv
  · obtain rfl : k = k' := Subtype.ext (key_injective c k.2 k'.2 huv)
    rw [coordMatrix_inl, cellMatrix_apply_eq]
    rfl
  · have := key_neg c k.2
    omega
  · have := key_neg c k.2
    have := key_neg c k'.2
    omega
  · have := key_neg c k'.2
    omega
  · rfl
  · have := key_neg c k'.2
    omega
  · have := key_neg c k.2
    have := key_neg c k'.2
    omega
  · have := key_neg c k.2
    omega
  · obtain rfl : k = k' := Subtype.ext (key_injective c k.2 k'.2 (neg_inj.mp huv))
    have key := twist_gramUnit_apply b n g (cellPos c (.inr (.inr ⟨k, i⟩)))
      (cellPos c (.inr (.inr ⟨k, j⟩)))
    rw [ht] at key
    rw [key, coordMatrix_inr, cellMatrix_apply_eq]
    simp only [cellPos, Fin.rev_rev, gramSign_blockPos, inv_one, Units.val_one, one_mul, mul_one]
    rfl

/-! ### The flag stabilizer -/

theorem mem_flag_iff {k : ℕ} {v : Index b n → F} :
    v ∈ flag b n F k ↔ ∀ i : Index b n, k ≤ i.val → v i = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, hj, rfl⟩ := h
      intro i hi
      exact Pi.single_eq_of_ne (show i ≠ j from ne_of_gt (Fin.lt_def.mpr (hj.trans_le hi))) _
    | zero => simp
    | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
    | smul a x _ hx => intro i hi; simp [hx i hi]
  · intro hv
    have he : (∑ i, v i • Pi.single i (1 : F)) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hv i (le_of_not_gt hi)]

theorem flag_map_eq_iff (g : GeneralLinear (size b n) F) (k : ℕ) :
    (flag b n F k).map (Matrix.toLin' g.val) = flag b n F k ↔
      (flag b n F k).map (Matrix.toLin' g.val) ≤ flag b n F k ∧
        (flag b n F k).map (Matrix.toLin' (g⁻¹).val) ≤ flag b n F k := by
  rw [le_antisymm_iff]
  apply and_congr_right'
  constructor
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (h hw)
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec] using hx
  · intro h v hv
    refine Submodule.mem_map.mpr ⟨_, h (Submodule.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, g.mul_inv,
      Matrix.one_mulVec]

theorem flag_map_le_iff (G : Matrix (Index b n) (Index b n) F) (k : ℕ) :
    (flag b n F k).map (Matrix.toLin' G) ≤ flag b n F k ↔
      ∀ i j : Index b n, k ≤ i.val → j.val < k → G i j = 0 := by
  rw [Submodule.map_le_iff_le_comap]
  unfold flag
  rw [Submodule.span_le]
  constructor
  · intro h i j hi hj
    have hv := Submodule.mem_comap.mp (h (show Pi.single j (1 : F) ∈
      {v | ∃ l : Index b n, l.val < k ∧ v = Pi.single l 1} from ⟨j, hj, rfl⟩))
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply] using
      mem_flag_iff.mp hv i hi
  · rintro h _ ⟨j, hj, rfl⟩
    apply Submodule.mem_comap.mpr
    apply mem_flag_iff.mpr
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact fun i hi => h i j hi hj

theorem cutLabel_lt_of_end {k : ℕ} (hk : k ∈ c.ends) {i j : Index b n} (hi : k ≤ i.val)
    (hj : j.val < k) : cutLabel b c j < cutLabel b c i := by
  have hjl : (j : ℕ) < c.last := hj.trans_le (end_le_last c hk)
  have hlt : (c.ends.filter (· ≤ (j : ℕ))).card < (c.ends.filter (· ≤ (i : ℕ))).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, Finset.mem_filter.mpr ⟨hk, hi⟩, ?_⟩
      rw [Finset.mem_filter]
      omega
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, by omega⟩
  have hj' : cutLabel b c j = ((c.ends.filter (· ≤ (j : ℕ))).card : ℤ) - c.ends.card := by
    rw [cutLabel, ite_eq_left hjl]
  by_cases hil : (i : ℕ) < c.last
  · have hi' : cutLabel b c i = ((c.ends.filter (· ≤ (i : ℕ))).card : ℤ) - c.ends.card := by
      rw [cutLabel, ite_eq_left hil]
    rw [hj', hi']
    omega
  · have := cutLabel_nonneg c (not_lt.mp hil)
    have := Finset.card_filter_le c.ends (· ≤ (i : ℕ))
    rw [hj']
    omega

theorem le_of_cutLabel_lt (k : c.ends) (i : Fin (c.width k)) {x : Index b n}
    (h : cutLabel b c (blockPos b c k i) < cutLabel b c x) : (k : ℕ) ≤ x := by
  by_contra hx
  rw [not_le] at hx
  by_cases hxy : (x : ℕ) ≤ blockPos b c k i
  · exact absurd (cutLabel_monotone c (show x ≤ blockPos b c k i from hxy)) (not_le.mpr h)
  · rw [not_le] at hxy
    have hs : c.start k ≤ x := by rw [blockPos_val] at hxy; omega
    have hw : (x : ℕ) - c.start k < c.width k := by rw [width_eq]; omega
    have hx' : blockPos b c k ⟨x - c.start k, hw⟩ = x :=
      Fin.ext (by rw [blockPos_val]; simp only; omega)
    rw [← hx', cutLabel_blockPos, cutLabel_blockPos] at h
    exact lt_irrefl _ h

theorem apply_eq_zero_of_flags {G : Matrix (Index b n) (Index b n) F}
    (hG : ∀ k ∈ c.ends, ∀ i j : Index b n, k ≤ i.val → j.val < k → G i j = 0)
    {x y : Index b n} (hy : (y : ℕ) < c.last) (hxy : cutLabel b c y < cutLabel b c x) :
    G x y = 0 := by
  obtain ⟨k, i, rfl⟩ := exists_blockPos c hy
  exact hG k k.2 x _ (le_of_cutLabel_lt c k i hxy) (blockPos_lt_end c k i)

theorem flagStabilizer_iff (g : points b n F) :
    g ∈ ((shape (cutLabel b c)).parabolic F).comap (points b n F).subtype ↔
      ∀ k ∈ c.ends, (flag b n F k).map (Matrix.toLin' g.val.val) = flag b n F k := by
  rw [Subgroup.mem_comap, Subgroup.coe_subtype, mem_parabolic_iff F (cutLabel_monotone c)]
  simp only [flag_map_eq_iff, flag_map_le_iff]
  constructor
  · intro hg k hk
    have hg' : IsUpper (cutLabel b c) (((g : GeneralLinear (size b n) F)⁻¹ :
        GeneralLinear (size b n) F) : Matrix (Index b n) (Index b n) F) :=
      (mem_parabolic_iff F (cutLabel_monotone c) _).mp
        (inv_mem ((mem_parabolic_iff F (cutLabel_monotone c) _).mpr hg))
    exact ⟨fun i j hi hj => hg i j (cutLabel_lt_of_end c hk hi hj),
      fun i j hi hj => hg' i j (cutLabel_lt_of_end c hk hi hj)⟩
  · intro h x y hxy
    by_cases hy : (y : ℕ) < c.last
    · exact apply_eq_zero_of_flags c (fun k hk => (h k hk).1) hy hxy
    · have hy0 := cutLabel_nonneg c (not_lt.mp hy)
      have hxr : ((x.rev : Index b n) : ℕ) < c.last := rev_lt_last_of_cutLabel_pos (by omega)
      have hrev : cutLabel b c x.rev < cutLabel b c y.rev := by
        rw [cutLabel_isSelfDual c x, cutLabel_isSelfDual c y]
        omega
      have hp := ((mem_points_iff (g : GeneralLinear (size b n) F)).mp g.2).1
      have key := twist_gramUnit_apply b n (g : GeneralLinear (size b n) F) x y
      rw [hp] at key
      rw [key, apply_eq_zero_of_flags c (fun k hk => (h k hk).2) hxr hrev, mul_zero, zero_mul]

/-! ### The Levi subgroup as a product -/

variable (b F) in
/-- The Levi subgroup of a set of cuts, inside the points. -/
abbrev leviM : Subgroup (points b n F) :=
  ((shape (cutLabel b c)).leviSubgroup F).comap (points b n F).subtype

theorem isBlockDiagonal_of_mem (g : leviM b c F) :
    IsBlockDiagonal (cutLabel b c)
      (((g : points b n F) : GeneralLinear (size b n) F) : Matrix (Index b n) (Index b n) F) :=
  (mem_leviSubgroup_iff F (cutLabel_monotone c) _).mp g.2

theorem isBlockDiagonal_inv_of_mem (g : leviM b c F) :
    IsBlockDiagonal (cutLabel b c)
      ((((g : points b n F) : GeneralLinear (size b n) F)⁻¹ : GeneralLinear (size b n) F) :
        Matrix (Index b n) (Index b n) F) :=
  (mem_leviSubgroup_iff F (cutLabel_monotone c) _).mp (inv_mem g.2)

/-- The blocks of an element of the Levi subgroup. -/
def leviBlocks (g : leviM b c F) : c.Blocks F × GeneralLinear (size b (n - c.last)) F :=
  blockUnits c (g : points b n F) (isBlockDiagonal_of_mem c g) (isBlockDiagonal_inv_of_mem c g)

theorem leviHom_leviBlocks (g : leviM b c F) :
    leviHom b c F (leviBlocks c g) = ((g : points b n F) : GeneralLinear (size b n) F) :=
  leviHom_blockUnits c _ _ _ (g : points b n F).2

theorem leviBlocks_snd_mem (g : leviM b c F) :
    (leviBlocks c g).2 ∈ points b (n - c.last) F := by
  rw [← leviHom_mem_points_iff c (leviBlocks c g).1, Prod.mk.eta, leviHom_leviBlocks]
  exact (g : points b n F).2

/-- The block matrix of a family of blocks and an element of the smaller group, as an element
of the Levi subgroup. -/
def leviMap (p : c.Blocks F × points b (n - c.last) F) : leviM b c F :=
  ⟨⟨leviHom b c F (p.1, (p.2 : GeneralLinear (size b (n - c.last)) F)),
      (leviHom_mem_points_iff c p.1 _).mpr p.2.2⟩,
    Subgroup.mem_comap.mpr (leviHom_mem_leviSubgroup c p.1 _)⟩

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F]

omit [IsTopologicalRing F] in
theorem continuous_cellMatrix : Continuous fun a : c.Blocks F => cellMatrix c a :=
  Continuous.matrix_blockDiagonal'
    (continuous_pi fun k => Units.continuous_val.comp (continuous_apply k))

theorem continuous_leviHom : Continuous (leviHom b c F) := by
  have hval : Continuous fun p : c.Blocks F × GeneralLinear (size b (n - c.last)) F =>
      (leviHom b c F p : Matrix (Index b n) (Index b n) F) := by
    simp only [coe_leviHom, coordMatrix]
    refine Continuous.matrix_reindex ?_ _ _
    exact Continuous.matrix_fromBlocks ((continuous_cellMatrix c).comp continuous_fst)
      continuous_const continuous_const
      (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_snd) continuous_const
        continuous_const
        (((continuous_cellMatrix c).comp (continuous_inv.comp continuous_fst)).matrix_transpose))
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  have h : (fun p => (((leviHom b c F p)⁻¹ : GeneralLinear (size b n) F) :
      Matrix (Index b n) (Index b n) F)) =
      fun p => (leviHom b c F p⁻¹ : Matrix (Index b n) (Index b n) F) :=
    funext fun p => by rw [map_inv]
  rw [h]
  exact hval.comp continuous_inv

/-- The Levi subgroup of the cuts `c` is `∏_{k ∈ c.ends} GL_{width k} × G_{n - c.last}`. -/
def leviEquiv : (c.Blocks F × points b (n - c.last) F) ≃ₜ* leviM b c F where
  toFun := leviMap c
  invFun g := ((leviBlocks c g).1, ⟨(leviBlocks c g).2, leviBlocks_snd_mem c g⟩)
  left_inv p := by
    obtain ⟨a, h⟩ := p
    have e := blockUnits_leviHom c a (h : GeneralLinear (size b (n - c.last)) F)
      (isBlockDiagonal_of_mem c (leviMap c (a, h))) (isBlockDiagonal_inv_of_mem c (leviMap c (a, h)))
    rw [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Subtype.ext e.2)
  right_inv g := Subtype.ext (Subtype.ext (leviHom_leviBlocks c g))
  map_mul' p q := Subtype.ext (Subtype.ext (map_mul (leviHom b c F) (p.1, p.2.1) (q.1, q.2.1)))
  continuous_toFun := (((continuous_leviHom c).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hg : Continuous fun g : leviM b c F => ((g : points b n F) : GeneralLinear (size b n) F) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hv := Units.continuous_val.comp hg
    have hi := Units.continuous_coe_inv.comp hg
    refine Continuous.prodMk (continuous_pi fun k => Units.continuous_iff.mpr ⟨?_, ?_⟩)
      (Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _)
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _
    · exact hv.matrix_submatrix _ _
    · exact hi.matrix_submatrix _ _

theorem leviEquiv_apply (p : c.Blocks F × points b (n - c.last) F) :
    ((leviEquiv c p : points b n F) : GeneralLinear (size b n) F) =
      leviHom b c F (p.1, (p.2 : GeneralLinear (size b (n - c.last)) F)) := rfl

end Topology

end LeviBlocks

open LeviBlocks in
theorem flagStabilizerStatement : FlagStabilizerStatement.{u} := by
  intro p _ F b n c g
  exact flagStabilizer_iff c g

open LeviBlocks in
theorem leviStatement : LeviStatement.{u} := by
  intro p _ F b n c
  have key : ∀ (a : c.Blocks F.Carrier) (h : points b (n - c.last) F.Carrier),
      (∀ (k : c.ends) (i j : Fin (c.width k)),
        (((leviEquiv c (a, h) : points b n F.Carrier) : GeneralLinear (size b n) F.Carrier) :
          Matrix (Index b n) (Index b n) F.Carrier) (blockPos b c k i) (blockPos b c k j) =
            (a k).val i j) ∧
      ∀ x y : Index b (n - c.last),
        (((leviEquiv c (a, h) : points b n F.Carrier) : GeneralLinear (size b n) F.Carrier) :
          Matrix (Index b n) (Index b n) F.Carrier) (middlePos b c x) (middlePos b c y) =
            h.val.val x y := fun a h =>
    ⟨fun k i j => by rw [leviEquiv_apply]; exact leviHom_blockPos c a h.1 k i j,
      fun x y => by rw [leviEquiv_apply]; exact leviHom_middlePos c a h.1 x y⟩
  exact ⟨leviEquiv c, key⟩

/-- The flag and Levi descriptions of the standard parabolics of `Sp_{2n}` and `SO_{2n+1}`. -/
theorem leviHypothesesStatement : LeviHypothesesStatement.{u} :=
  ⟨flagStabilizerStatement, leviStatement⟩

end Langlands.Endoscopy.SplitBC
