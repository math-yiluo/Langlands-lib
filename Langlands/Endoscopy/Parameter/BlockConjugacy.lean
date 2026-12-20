import Langlands.Endoscopy.Parameter.BlockSum
import Mathlib.Data.Matrix.PEquiv

/-! # Simultaneous conjugacy of matrix families and block presentations -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix

/-! ### Enumerations of a multiset -/

/-- Two enumerations of the same multiset differ by a bijection of their index types. -/
theorem exists_equiv_of_map_univ_eq {ι ι' L : Type*} [Fintype ι] [Fintype ι'] [DecidableEq L]
    (v : ι → L) (w : ι' → L)
    (h : (Finset.univ : Finset ι).val.map v = (Finset.univ : Finset ι').val.map w) :
    ∃ σ : ι ≃ ι', ∀ i, w (σ i) = v i := by
  have hc : ∀ l, Fintype.card {i // v i = l} = Fintype.card {j // w j = l} := by
    intro l
    have := congrArg (Multiset.count l) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using this
  let f : ∀ l, {i // v i = l} ≃ {j // w j = l} := fun l => Fintype.equivOfCardEq (hc l)
  exact ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv w)), fun i => (f (v i) ⟨i, rfl⟩).2⟩

/-- Enumerating over a sum of index types concatenates the two enumerations. -/
theorem map_univ_sum {ι ι' L : Type*} [Fintype ι] [Fintype ι'] (f : ι ⊕ ι' → L) :
    (Finset.univ : Finset (ι ⊕ ι')).val.map f =
      (Finset.univ : Finset ι).val.map (fun i => f (Sum.inl i)) +
        (Finset.univ : Finset ι').val.map (fun i => f (Sum.inr i)) := by
  rw [← Finset.univ_disjSum_univ]
  exact Multiset.map_disjSum _

/-! ### Simultaneous conjugacy -/

section SimConj
variable {X : Type*} {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype o] [DecidableEq o]

/-- Two families of square complex matrices indexed by `X` are simultaneously conjugate,
after an identification `e` of their index types: `P A(t) P⁻¹ = B(t)` for all `t`, with `B`
read in the indices of `A` through `e`. -/
def SimConj (A : X → Matrix m m ℂ) (B : X → Matrix n n ℂ) : Prop :=
  ∃ (e : n ≃ m) (P : (Matrix m m ℂ)ˣ), ∀ t, (P : Matrix m m ℂ) * A t = reindex e e (B t) * P

/-- An invertible matrix read in other indices. -/
def reindexUnits (e : m ≃ n) : (Matrix m m ℂ)ˣ →* (Matrix n n ℂ)ˣ :=
  Units.map (reindexAlgEquiv ℂ ℂ e : Matrix m m ℂ →* Matrix n n ℂ)

theorem coe_reindexUnits (e : m ≃ n) (P : (Matrix m m ℂ)ˣ) :
    (reindexUnits e P : Matrix n n ℂ) = reindex e e (P : Matrix m m ℂ) := rfl

omit [DecidableEq m] [DecidableEq n] in
theorem reindex_mul_reindex (e : m ≃ n) (M N : Matrix m m ℂ) :
    reindex e e M * reindex e e N = reindex e e (M * N) := by
  simp only [reindex_apply, submatrix_mul_equiv]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o] in
theorem reindex_reindex (e : m ≃ n) (f : n ≃ o) (M : Matrix m m ℂ) :
    reindex f f (reindex e e M) = reindex (e.trans f) (e.trans f) M := by
  ext i j
  simp [reindex_apply]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- A matrix is the reindexing of another exactly when their entries agree along `e`. -/
theorem eq_reindex_iff (e : n ≃ m) (M : Matrix m m ℂ) (N : Matrix n n ℂ) :
    M = reindex e e N ↔ ∀ i j, M (e i) (e j) = N i j := by
  constructor
  · rintro rfl i j
    simp [reindex_apply]
  · intro h
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp [reindex_apply, h]

theorem SimConj.refl (A : X → Matrix m m ℂ) : SimConj A A :=
  ⟨Equiv.refl m, 1, fun t => by simp⟩

theorem SimConj.symm {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B) :
    SimConj B A := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨e.symm, reindexUnits e.symm P⁻¹, fun t => ?_⟩
  have h1 : ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * reindex e e (B t) =
      A t * ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by
    calc ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * reindex e e (B t)
        = ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (reindex e e (B t) * P) *
            ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by simp [mul_assoc]
      _ = ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (P * A t) *
            ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by rw [hP]
      _ = A t * ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by simp [← mul_assoc]
  have h2 := congrArg (reindex e.symm e.symm) h1
  rw [← reindex_mul_reindex, ← reindex_mul_reindex, reindex_reindex] at h2
  simpa [coe_reindexUnits] using h2

omit [Fintype o] [DecidableEq o] in
theorem SimConj.trans {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} {C : X → Matrix o o ℂ}
    (h₁ : SimConj A B) (h₂ : SimConj B C) : SimConj A C := by
  obtain ⟨e, P, hP⟩ := h₁
  obtain ⟨f, Q, hQ⟩ := h₂
  refine ⟨f.trans e, reindexUnits e Q * P, fun t => ?_⟩
  have h := congrArg (reindex e e) (hQ t)
  rw [Units.val_mul, coe_reindexUnits, mul_assoc, hP t, ← mul_assoc, reindex_mul_reindex,
    h, ← reindex_mul_reindex, reindex_reindex, mul_assoc]

omit [DecidableEq n] in
/-- Simultaneously conjugate families have index types of the same size. -/
theorem SimConj.card_eq {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B) :
    Fintype.card m = Fintype.card n := by
  obtain ⟨e, -, -⟩ := h
  exact (Fintype.card_congr e).symm

omit [DecidableEq n] in
/-- Simultaneously conjugate families have the same traces. -/
theorem SimConj.trace_eq {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B)
    (t : X) : trace (A t) = trace (B t) := by
  obtain ⟨e, P, hP⟩ := h
  have h1 : A t = ((P⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (reindex e e (B t) * P) := by
    rw [← hP, ← mul_assoc]
    simp
  rw [h1, trace_mul_comm, mul_assoc]
  simp [trace, reindex_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

omit [Fintype n] [DecidableEq n] in
/-- A family is conjugate to its own reindexing. -/
theorem SimConj.of_reindex (e : n ≃ m) (B : X → Matrix n n ℂ) :
    SimConj (fun t => reindex e e (B t)) B :=
  ⟨e, 1, fun t => by simp⟩

/-- The permutation matrix of `e`, as an invertible matrix. -/
def permUnits (e : m ≃ m) : (Matrix m m ℂ)ˣ where
  val := e.symm.toPEquiv.toMatrix
  inv := e.toPEquiv.toMatrix
  val_inv := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  inv_val := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- Reindexing along `e` is conjugation by the permutation matrix of `e`. -/
theorem permUnits_mul (e : m ≃ m) (M : Matrix m m ℂ) :
    (permUnits e : Matrix m m ℂ) * M = reindex e e M * permUnits e := by
  change e.symm.toPEquiv.toMatrix * M = reindex e e M * e.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, reindex_apply]
  ext i j
  simp

/-- On a common index type, simultaneous conjugacy is conjugacy by a single invertible matrix,
without reindexing. -/
theorem SimConj.exists_units {A B : X → Matrix m m ℂ} (h : SimConj A B) :
    ∃ P : (Matrix m m ℂ)ˣ, ∀ t, (P : Matrix m m ℂ) * A t = B t * P := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨(permUnits e)⁻¹ * P, fun t => ?_⟩
  have hS := permUnits_mul e (B t)
  have h1 : (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * reindex e e (B t) =
      B t * (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by
    calc (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * reindex e e (B t)
        = (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) *
            (reindex e e (B t) * permUnits e) *
            (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by simp [mul_assoc]
      _ = (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (permUnits e * B t) *
            (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by rw [hS]
      _ = B t * (((permUnits e)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by simp [← mul_assoc]
  rw [Units.val_mul, mul_assoc, hP t, ← mul_assoc, h1, mul_assoc]

/-- An invertible block-diagonal matrix with two blocks. -/
def fromBlocksUnits {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (P : (Matrix m₁ m₁ ℂ)ˣ) (Q : (Matrix m₂ m₂ ℂ)ˣ) : (Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ)ˣ where
  val := fromBlocks P 0 0 Q
  inv := fromBlocks ((P⁻¹ : (Matrix m₁ m₁ ℂ)ˣ) : Matrix m₁ m₁ ℂ) 0 0
    ((Q⁻¹ : (Matrix m₂ m₂ ℂ)ˣ) : Matrix m₂ m₂ ℂ)
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

/-- Simultaneous conjugacy is compatible with block sums of two families. -/
theorem SimConj.fromBlocks {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂]
    [DecidableEq m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁ : X → Matrix m₁ m₁ ℂ} {A₂ : X → Matrix m₂ m₂ ℂ} {B₁ : X → Matrix n₁ n₁ ℂ}
    {B₂ : X → Matrix n₂ n₂ ℂ} (h₁ : SimConj A₁ B₁) (h₂ : SimConj A₂ B₂) :
    SimConj (fun t => Matrix.fromBlocks (A₁ t) 0 0 (A₂ t))
      (fun t => Matrix.fromBlocks (B₁ t) 0 0 (B₂ t)) := by
  obtain ⟨e₁, P₁, hP₁⟩ := h₁
  obtain ⟨e₂, P₂, hP₂⟩ := h₂
  refine ⟨Equiv.sumCongr e₁ e₂, fromBlocksUnits P₁ P₂, fun t => ?_⟩
  have hr : reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂)
      (Matrix.fromBlocks (B₁ t) 0 0 (B₂ t)) =
      Matrix.fromBlocks (reindex e₁ e₁ (B₁ t)) 0 0 (reindex e₂ e₂ (B₂ t)) := by
    ext (i | i) (j | j) <;> simp [reindex_apply]
  rw [hr]
  simp [fromBlocksUnits, fromBlocks_multiply, hP₁ t, hP₂ t]

/-- Exchanging the two blocks of a block sum is a simultaneous conjugacy. -/
theorem SimConj.fromBlocks_comm {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂]
    [DecidableEq m₂] (A₁ : X → Matrix m₁ m₁ ℂ) (A₂ : X → Matrix m₂ m₂ ℂ) :
    SimConj (fun t => Matrix.fromBlocks (A₁ t) 0 0 (A₂ t))
      (fun t => Matrix.fromBlocks (A₂ t) 0 0 (A₁ t)) := by
  refine ⟨Equiv.sumComm m₂ m₁, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one, eq_reindex_iff]
  rintro (i | i) (j | j) <;> simp

/-- An invertible block-diagonal matrix. -/
def blockDiagonalUnits {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (P : ∀ i, (Matrix (κ i) (κ i) ℂ)ˣ) :
    (Matrix (Σ i, κ i) (Σ i, κ i) ℂ)ˣ where
  val := blockDiagonal' fun i => (P i : Matrix (κ i) (κ i) ℂ)
  inv := blockDiagonal' fun i => ((P i)⁻¹ : (Matrix (κ i) (κ i) ℂ)ˣ)
  val_inv := by
    rw [← blockDiagonal'_mul]
    simp only [Units.mul_inv]
    exact blockDiagonal'_one
  inv_val := by
    rw [← blockDiagonal'_mul]
    simp only [Units.inv_mul]
    exact blockDiagonal'_one

/-- Blockwise simultaneous conjugacy gives conjugacy of the block-diagonal sums. -/
theorem SimConj.blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {κ μ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    {A : ∀ i, X → Matrix (κ i) (κ i) ℂ} {B : ∀ i, X → Matrix (μ i) (μ i) ℂ}
    (h : ∀ i, SimConj (A i) (B i)) :
    SimConj (fun t => Matrix.blockDiagonal' fun i => A i t)
      (fun t => Matrix.blockDiagonal' fun i => B i t) := by
  choose e P hP using h
  refine ⟨Equiv.sigmaCongrRight e, blockDiagonalUnits P, fun t => ?_⟩
  have hr : reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e)
      (Matrix.blockDiagonal' fun i => B i t) =
      Matrix.blockDiagonal' fun i => reindex (e i) (e i) (B i t) := by
    rw [eq_comm, eq_reindex_iff]
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simp [blockDiagonal'_apply_eq, reindex_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ hij]
  rw [hr]
  simp only [blockDiagonalUnits, ← blockDiagonal'_mul]
  congr 1
  funext k
  exact hP k t

/-- Permuting the blocks of a block-diagonal sum is a simultaneous conjugacy. -/
theorem SimConj.blockDiagonal'_comp {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {κ : ι' → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (σ : ι ≃ ι') (B : ∀ i, X → Matrix (κ i) (κ i) ℂ) :
    SimConj (fun t => Matrix.blockDiagonal' fun i' => B i' t)
      (fun t => Matrix.blockDiagonal' fun i => B (σ i) t) := by
  refine ⟨Equiv.sigmaCongrLeft σ, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one, eq_reindex_iff]
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp [Equiv.sigmaCongrLeft, blockDiagonal'_apply_eq]
  · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    simp [Equiv.sigmaCongrLeft, blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hσ]

/-- A block-diagonal sum over a sum of index types is the sum of the two partial sums. -/
theorem SimConj.blockDiagonal'_sum {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {κ : ι ⊕ ι' → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (B : ∀ i, X → Matrix (κ i) (κ i) ℂ) :
    SimConj (fun t => Matrix.blockDiagonal' fun s => B s t)
      (fun t => Matrix.fromBlocks (Matrix.blockDiagonal' fun i => B (Sum.inl i) t) 0 0
        (Matrix.blockDiagonal' fun i => B (Sum.inr i) t)) := by
  refine ⟨(Equiv.sumSigmaDistrib κ).symm, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one, eq_reindex_iff]
  rintro (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩)
  · by_cases hij : i = j
    · subst hij
      simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_eq]
    · have hs : (Sum.inl i : ι ⊕ ι') ≠ Sum.inl j := fun h => hij (Sum.inl_injective h)
      simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_ne _ _ _ hij,
        blockDiagonal'_apply_ne _ _ _ hs]
  · simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_ne _ _ _ Sum.inl_ne_inr]
  · simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_ne _ _ _ Sum.inr_ne_inl]
  · by_cases hij : i = j
    · subst hij
      simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_eq]
    · have hs : (Sum.inr i : ι ⊕ ι') ≠ Sum.inr j := fun h => hij (Sum.inr_injective h)
      simp [Equiv.sumSigmaDistrib, blockDiagonal'_apply_ne _ _ _ hij,
        blockDiagonal'_apply_ne _ _ _ hs]

/-- A block-diagonal sum with a single block. -/
theorem SimConj.blockDiagonal'_unique {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (B : ∀ i, X → Matrix (κ i) (κ i) ℂ) :
    SimConj (B default) (fun t => Matrix.blockDiagonal' fun i => B i t) := by
  refine ⟨Equiv.uniqueSigma κ, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one, eq_reindex_iff]
  rintro ⟨i, a⟩ ⟨j, b⟩
  obtain rfl := Unique.eq_default i
  obtain rfl := Unique.eq_default j
  simp [Equiv.uniqueSigma, blockDiagonal'_apply_eq]

omit [Fintype n] [DecidableEq n] in
/-- A family on an empty index type is conjugate to any other such family. -/
theorem SimConj.of_isEmpty [IsEmpty m] [IsEmpty n] (A : X → Matrix m m ℂ)
    (B : X → Matrix n n ℂ) : SimConj A B :=
  ⟨Equiv.equivOfIsEmpty n m, 1, fun t => by ext i; exact isEmptyElim i⟩

end SimConj

/-! ### Presentations by blocks -/

section Presents
variable {X : Type*} {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {L : Type*} (κ : L → Type*) [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
  (B : ∀ l, X → Matrix (κ l) (κ l) ℂ)

/-- `A` is simultaneously conjugate to the block-diagonal sum of the blocks `B l`, with `l`
running through the multiset `M` counted with multiplicity, in some order. -/
def Presents (A : X → Matrix m m ℂ) (M : Multiset L) : Prop :=
  ∃ (r : ℕ) (v : Fin r → L), Finset.univ.val.map v = M ∧
    SimConj A (fun t => Matrix.blockDiagonal' fun i => B (v i) t)

variable {κ B}

/-- Any finite enumeration of `M` may be used. -/
theorem Presents.of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {A : X → Matrix m m ℂ}
    {M : Multiset L} (v : ι → L) (hv : Finset.univ.val.map v = M)
    (h : SimConj A (fun t => Matrix.blockDiagonal' fun i => B (v i) t)) : Presents κ B A M := by
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => v (σ.symm i), ?_, ?_⟩
  · rw [← hv]
    calc _ = Multiset.map v (Multiset.map σ.symm Finset.univ.val) := by
          rw [Multiset.map_map]; rfl
      _ = _ := by rw [Multiset.map_univ_val_equiv]
  · exact h.trans (SimConj.blockDiagonal'_comp σ.symm fun i => B (v i))

omit [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] in
/-- Presentations are invariant under simultaneous conjugacy. -/
theorem Presents.congr {A : X → Matrix m m ℂ} {A' : X → Matrix n n ℂ} {M : Multiset L}
    (h : SimConj A A') (hA : Presents κ B A' M) : Presents κ B A M := by
  obtain ⟨r, v, hv, h'⟩ := hA
  exact ⟨r, v, hv, h.trans h'⟩

/-- The presentation by a multiset determines the family up to simultaneous conjugacy. -/
theorem Presents.unique [DecidableEq L] {A : X → Matrix m m ℂ} {A' : X → Matrix n n ℂ}
    {M : Multiset L} (h : Presents κ B A M) (h' : Presents κ B A' M) : SimConj A A' := by
  obtain ⟨r, v, hv, hA⟩ := h
  obtain ⟨r', v', hv', hA'⟩ := h'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq v' v (hv'.trans hv.symm)
  have hv'' : v' = fun i => v (σ i) := funext fun i => (hσ i).symm
  subst hv''
  exact hA.trans ((SimConj.blockDiagonal'_comp σ fun i => B (v i)).trans hA'.symm)

/-- A single block presents itself. -/
theorem Presents.single (l : L) : Presents κ B (B l) {l} :=
  Presents.of_fintype (fun _ : Unit => l) rfl (SimConj.blockDiagonal'_unique fun _ => B l)

omit [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] in
/-- The empty multiset presents the families on an empty index type. -/
theorem Presents.zero [IsEmpty m] (A : X → Matrix m m ℂ) : Presents κ B A 0 :=
  ⟨0, Fin.elim0, by simp, SimConj.of_isEmpty _ _⟩

omit [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] in
/-- Only families on an empty index type are presented by the empty multiset. -/
theorem Presents.isEmpty {A : X → Matrix m m ℂ} (h : Presents κ B A 0) : IsEmpty m := by
  obtain ⟨r, v, hv, e, -, -⟩ := h
  have hr : r = 0 := by simpa using congrArg Multiset.card hv
  subst hr
  exact e.symm.isEmpty

/-- Block sums of presented families are presented by the sum of the multisets. -/
theorem Presents.add {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {A₁ : X → Matrix m₁ m₁ ℂ} {A₂ : X → Matrix m₂ m₂ ℂ} {M₁ M₂ : Multiset L}
    (h₁ : Presents κ B A₁ M₁) (h₂ : Presents κ B A₂ M₂) :
    Presents κ B (fun t => Matrix.fromBlocks (A₁ t) 0 0 (A₂ t)) (M₁ + M₂) := by
  obtain ⟨r₁, v₁, hv₁, hA₁⟩ := h₁
  obtain ⟨r₂, v₂, hv₂, hA₂⟩ := h₂
  refine Presents.of_fintype (Sum.elim v₁ v₂) ?_ ?_
  · rw [map_univ_sum, ← hv₁, ← hv₂]
    rfl
  · exact (hA₁.fromBlocks hA₂).trans (SimConj.blockDiagonal'_sum fun i => B (Sum.elim v₁ v₂ i)).symm

/-- **Block sums from presentations.** If `A` is presented by `M₁ + M₂`, `A₁` by `M₁` and `A₂`
by `M₂`, then `A` is simultaneously conjugate to the block sum of `A₁` and `A₂`. -/
theorem Presents.blockSum [DecidableEq L] {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {A : X → Matrix m m ℂ} {A₁ : X → Matrix m₁ m₁ ℂ}
    {A₂ : X → Matrix m₂ m₂ ℂ} {M₁ M₂ : Multiset L} (h : Presents κ B A (M₁ + M₂))
    (h₁ : Presents κ B A₁ M₁) (h₂ : Presents κ B A₂ M₂) :
    SimConj A (fun t => Matrix.fromBlocks (A₁ t) 0 0 (A₂ t)) :=
  h.unique (h₁.add h₂)

omit [∀ l, DecidableEq (κ l)] in
/-- The size of a presented family is the total size of the blocks. -/
theorem Presents.card_eq {A : X → Matrix m m ℂ} {M : Multiset L} (h : Presents κ B A M) :
    Fintype.card m = (M.map fun l => Fintype.card (κ l)).sum := by
  obtain ⟨r, v, rfl, hA⟩ := h
  rw [hA.card_eq, Fintype.card_sigma, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

omit [∀ l, DecidableEq (κ l)] in
/-- The trace of a presented family is the sum of the traces of the blocks. -/
theorem Presents.trace_eq {A : X → Matrix m m ℂ} {M : Multiset L} (h : Presents κ B A M)
    (t : X) : trace (A t) = (M.map fun l => trace (B l t)).sum := by
  obtain ⟨r, v, rfl, hA⟩ := h
  rw [hA.trace_eq, trace_blockDiagonal', Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- Change of the family of blocks along blockwise simultaneous conjugacies. -/
theorem Presents.map {L' : Type*} {κ' : L' → Type*} [∀ l, Fintype (κ' l)]
    [∀ l, DecidableEq (κ' l)] {B' : ∀ l, X → Matrix (κ' l) (κ' l) ℂ} (f : L → L')
    (hf : ∀ l, SimConj (B l) (B' (f l))) {A : X → Matrix m m ℂ} {M : Multiset L}
    (h : Presents κ B A M) : Presents κ' B' A (M.map f) := by
  obtain ⟨r, v, hv, hA⟩ := h
  refine ⟨r, fun i => f (v i), ?_, hA.trans (SimConj.blockDiagonal' fun i => hf (v i))⟩
  rw [← hv, Multiset.map_map]
  rfl

end Presents

/-! ### Block sums of L-parameters -/

section LParameter
variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W] {N N₁ N₂ : ℕ}

/-- `IsBlockSum` is simultaneous conjugacy of the values with the block sum of the values. -/
theorem isBlockSum_iff_simConj (φ : LRep k W N) (φ₁ : LRep k W N₁) (φ₂ : LRep k W N₂) :
    IsBlockSum φ φ₁ φ₂ ↔
      SimConj (fun x => (φ.val x : Matrix (Fin N) (Fin N) ℂ))
        (fun x => Matrix.fromBlocks (φ₁.val x : Matrix (Fin N₁) (Fin N₁) ℂ) 0 0
          (φ₂.val x : Matrix (Fin N₂) (Fin N₂) ℂ)) := by
  constructor
  · rintro ⟨e, g, hg⟩
    refine ⟨e, g, fun x => ?_⟩
    rw [← hg x]
    simp [mul_assoc]
  · rintro ⟨e, g, hg⟩
    refine ⟨e, g, fun x => ?_⟩
    have hx := hg x
    simp only at hx
    simp only [Units.val_mul]
    rw [hx, mul_assoc, Units.mul_inv, mul_one]

/-- The block sum is unchanged when the summands are replaced by conjugate parameters. -/
theorem IsBlockSum.congr {N₁' N₂' : ℕ} {φ : LRep k W N} {φ₁ : LRep k W N₁} {φ₂ : LRep k W N₂}
    {φ₁' : LRep k W N₁'} {φ₂' : LRep k W N₂'} (h : IsBlockSum φ φ₁ φ₂)
    (h₁ : SimConj (fun x => (φ₁.val x : Matrix (Fin N₁) (Fin N₁) ℂ))
      (fun x => (φ₁'.val x : Matrix (Fin N₁') (Fin N₁') ℂ)))
    (h₂ : SimConj (fun x => (φ₂.val x : Matrix (Fin N₂) (Fin N₂) ℂ))
      (fun x => (φ₂'.val x : Matrix (Fin N₂') (Fin N₂') ℂ))) : IsBlockSum φ φ₁' φ₂' := by
  rw [isBlockSum_iff_simConj] at h ⊢
  exact h.trans (h₁.fromBlocks h₂)

/-- Two L-parameters have the same class exactly when their values are simultaneously
conjugate. -/
theorem lClassOf_eq_iff_simConj (φ φ' : LRep k W N) :
    lClassOf φ = lClassOf φ' ↔
      SimConj (fun x => (φ.val x : Matrix (Fin N) (Fin N) ℂ))
        (fun x => (φ'.val x : Matrix (Fin N) (Fin N) ℂ)) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨Equiv.refl _, g, fun t => by simpa using congrArg Units.val (hg t)⟩
  · intro h
    obtain ⟨P, hP⟩ := h.exists_units
    exact Quotient.sound ⟨P, fun t => Units.ext (by simpa using hP t)⟩

/-- Exchanging the two summands of a block sum. -/
theorem IsBlockSum.comm {φ : LRep k W N} {φ₁ : LRep k W N₁} {φ₂ : LRep k W N₂}
    (h : IsBlockSum φ φ₁ φ₂) : IsBlockSum φ φ₂ φ₁ := by
  rw [isBlockSum_iff_simConj] at h ⊢
  exact h.trans (SimConj.fromBlocks_comm _ _)

/-- Block sums depend only on the L-parameter classes of the three parameters. -/
theorem IsBlockSum.of_lClassOf_eq {φ φ' : LRep k W N} {φ₁ φ₁' : LRep k W N₁}
    {φ₂ φ₂' : LRep k W N₂} (h : IsBlockSum φ φ₁ φ₂) (h₀ : lClassOf φ = lClassOf φ')
    (h₁ : lClassOf φ₁ = lClassOf φ₁') (h₂ : lClassOf φ₂ = lClassOf φ₂') :
    IsBlockSum φ' φ₁' φ₂' := by
  rw [isBlockSum_iff_simConj] at h ⊢
  rw [lClassOf_eq_iff_simConj] at h₀ h₁ h₂
  exact h₀.symm.trans (h.trans (h₁.fromBlocks h₂))

end LParameter

end Langlands.Endoscopy.Parameter
