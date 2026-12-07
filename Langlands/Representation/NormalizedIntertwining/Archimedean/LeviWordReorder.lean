import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule

/-!
# Weyl conjugation of block Levi words

Conjugation by the Weyl representative `w_σ` moves the block `σ⁻¹ i` of a block shape `B` to the
block `i` of `σB`. On iterated right derivatives along the words `leviWord B D` of the module
`InducedDistributionQuotient`, it turns the word of `B` into the word of `σB` for the permuted
words, after reordering the blocks; letters of different blocks commute, so the order of the
blocks does not matter. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Block-diagonal matrices -/

/-- The block-diagonal matrix with diagonal blocks `Z i`, in the standard coordinates. -/
def blockLieMatrix (B : BlockShape N) (Z : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal' Z)

theorem blockLieEmbedding_eq_blockLieMatrix (B : BlockShape N) (l : Fin B.length)
    (Y : Matrix (Fin (B.size l)) (Fin (B.size l)) F) :
    blockLieEmbedding B l Y =
      blockLieMatrix B (Pi.single (M := fun i => Matrix (Fin (B.size i)) (Fin (B.size i)) F) l Y) :=
  rfl

theorem blockLieMatrix_mul (B : BlockShape N)
    (Z₁ Z₂ : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    blockLieMatrix B Z₁ * blockLieMatrix B Z₂ = blockLieMatrix B fun i => Z₁ i * Z₂ i := by
  simp only [blockLieMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.blockDiagonal'_mul]

theorem blockLieMatrix_zero (B : BlockShape N) :
    blockLieMatrix B (fun i => (0 : Matrix (Fin (B.size i)) (Fin (B.size i)) F)) = 0 := by
  simp only [blockLieMatrix, Matrix.reindex_apply]
  rw [show (fun i => (0 : Matrix (Fin (B.size i)) (Fin (B.size i)) F)) = 0 from rfl,
    Matrix.blockDiagonal'_zero, Matrix.submatrix_zero]
  rfl

/-- Embedded matrices of two different blocks multiply to zero. -/
theorem blockLieEmbedding_mul_of_ne (B : BlockShape N) {a b : Fin B.length} (hab : a ≠ b)
    (Y₁ : Matrix (Fin (B.size a)) (Fin (B.size a)) F)
    (Y₂ : Matrix (Fin (B.size b)) (Fin (B.size b)) F) :
    blockLieEmbedding B a Y₁ * blockLieEmbedding B b Y₂ = 0 := by
  rw [blockLieEmbedding_eq_blockLieMatrix, blockLieEmbedding_eq_blockLieMatrix, blockLieMatrix_mul]
  convert blockLieMatrix_zero (F := F) B using 2
  funext k
  by_cases hka : k = a
  · subst hka
    rw [Pi.single_eq_of_ne hab, mul_zero]
  · rw [Pi.single_eq_of_ne hka, zero_mul]

/-- The exponential curve of a block-diagonal matrix is the block embedding of the exponential
curves of the blocks. -/
theorem expCurve_blockLieMatrix (B : BlockShape N)
    (Z : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) F) (t : ℝ) :
    expCurve F (blockLieMatrix B Z) t = B.leviEmbedding F fun i => expCurve F (Z i) t := by
  apply Units.ext
  rw [coe_expCurve, leviEmbedding_val]
  have h1 : t • blockLieMatrix B Z =
      Matrix.reindexAlgEquiv ℝ F B.indexEquiv (Matrix.blockDiagonal' (t • Z)) := by
    rw [Matrix.coe_reindexAlgEquiv, Matrix.blockDiagonal'_smul]
    rfl
  rw [h1, ← NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ F B.indexEquiv)
    (continuous_id.matrix_reindex _ _), Matrix.exp_blockDiagonal', Matrix.coe_reindexAlgEquiv]
  congr 2
  funext i
  rw [Pi.coe_exp]
  rfl

/-- The exponential curve `t ↦ exp(tA)` has derivative `A` at `0`. -/
theorem hasDerivAt_coe_expCurve (A : Matrix (Fin N) (Fin N) F) :
    HasDerivAt (fun t : ℝ => ((expCurve F A t : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)) A 0 := by
  have h := hasDerivAt_mul_expCurve (1 : Langlands.GeneralLinear N F) A 0
  simpa [expCurve_zero] using h

/-- Two directions with the same exponential curve are equal. -/
theorem eq_of_expCurve_eq {A A' : Matrix (Fin N) (Fin N) F}
    (h : ∀ t : ℝ, expCurve F A t = expCurve F A' t) : A = A' := by
  have h1 := hasDerivAt_coe_expCurve (F := F) A
  have h2 := hasDerivAt_coe_expCurve (F := F) A'
  have he : (fun t : ℝ => ((expCurve F A t : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)) = fun t => ((expCurve F A' t : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F) := funext fun t => by rw [h t]
  rw [he] at h1
  exact h1.unique h2

/-! ### Weyl conjugation -/

/-- `w_σ` conjugates the block-diagonal matrix of `B` with blocks `Z` to that of `σB` with
blocks `i ↦ Z (σ⁻¹ i)`. -/
theorem weylRepresentative_conj_blockLieMatrix (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (Z : ∀ i, Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    ((weylRepresentative F B σ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *
        blockLieMatrix B Z *
        (((weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F) :
          Matrix (Fin N) (Fin N) F) =
      blockLieMatrix (permutedShape B σ) fun i => Z (σ⁻¹ i) := by
  apply eq_of_expCurve_eq (F := F)
  intro t
  rw [← conj_expCurve, expCurve_blockLieMatrix, weylRepresentative_conj_leviEmbedding,
    expCurve_blockLieMatrix]

/-- `w_σ` conjugates the embedded block `σ⁻¹ i` of `B` to the embedded block `i` of `σB`. -/
theorem weylRepresentative_conj_blockLieEmbedding (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (i : Fin (permutedShape B σ).length)
    (Y : Matrix (Fin (B.size (σ⁻¹ i))) (Fin (B.size (σ⁻¹ i))) F) :
    ((weylRepresentative F B σ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *
        blockLieEmbedding B (σ⁻¹ i) Y *
        (((weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F) :
          Matrix (Fin N) (Fin N) F) =
      blockLieEmbedding (permutedShape B σ) i Y := by
  rw [blockLieEmbedding_eq_blockLieMatrix, weylRepresentative_conj_blockLieMatrix,
    blockLieEmbedding_eq_blockLieMatrix]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (σ⁻¹.injective.ne hk)]

/-! ### Commuting letters -/

theorem rightDerivative_zero_direction (f : Langlands.GeneralLinear N F → ℂ) :
    rightDerivative (matrixModel F N) 0 f = 0 := by
  funext g
  simp [rightDerivative]

/-- Right derivatives along commuting directions commute. -/
theorem rightDerivative_comm {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) {X Y : Matrix (Fin N) (Fin N) F}
    (hXY : X * Y = Y * X) :
    rightDerivative (matrixModel F N) X (rightDerivative (matrixModel F N) Y f) =
      rightDerivative (matrixModel F N) Y (rightDerivative (matrixModel F N) X f) := by
  have h := rightDerivative_commutator hf X Y
  rw [hXY, sub_self, rightDerivative_zero_direction] at h
  exact sub_eq_zero.mp h

/-- A letter commuting with every letter of a word can be moved past it. -/
theorem iteratedRightDerivative_cons_comm {X : Matrix (Fin N) (Fin N) F} :
    ∀ Ys : List (Matrix (Fin N) (Fin N) F), (∀ Y ∈ Ys, X * Y = Y * X) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
      iteratedRightDerivative F (X :: Ys) f = iteratedRightDerivative F (Ys ++ [X]) f
  | [], _, _, _ => rfl
  | Y :: Ys, h, f, hf => by
    change rightDerivative (matrixModel F N) X
        (rightDerivative (matrixModel F N) Y (iteratedRightDerivative F Ys f)) =
      rightDerivative (matrixModel F N) Y (iteratedRightDerivative F (Ys ++ [X]) f)
    rw [rightDerivative_comm (contMDiff_iteratedRightDerivative hf Ys) (h Y List.mem_cons_self)]
    congr 1
    exact iteratedRightDerivative_cons_comm Ys (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)) hf

/-- Two words whose letters commute with each other can be exchanged. -/
theorem iteratedRightDerivative_append_comm :
    ∀ Xs Ys : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ Xs, ∀ Y ∈ Ys, X * Y = Y * X) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
      iteratedRightDerivative F (Xs ++ Ys) f = iteratedRightDerivative F (Ys ++ Xs) f
  | [], Ys, _, f, _ => by simp
  | X :: Xs, Ys, h, f, hf => by
    have ih := iteratedRightDerivative_append_comm Xs Ys
      (fun X' hX' => h X' (List.mem_cons_of_mem _ hX')) hf
    change rightDerivative (matrixModel F N) X (iteratedRightDerivative F (Xs ++ Ys) f) = _
    rw [ih, iteratedRightDerivative_append _ Ys Xs,
      iteratedRightDerivative_append _ Ys (X :: Xs)]
    have hc := iteratedRightDerivative_cons_comm Ys (h X List.mem_cons_self)
      (contMDiff_iteratedRightDerivative hf Xs)
    rw [iteratedRightDerivative_append] at hc
    exact hc

/-- Permuting blocks of mutually commuting words does not change the iterated derivative. -/
theorem iteratedRightDerivative_flatMap_perm {ι : Type*}
    (W : ι → List (Matrix (Fin N) (Fin N) F))
    (hW : ∀ a b, a ≠ b → ∀ X ∈ W a, ∀ Y ∈ W b, X * Y = Y * X) {l₁ l₂ : List ι}
    (hp : l₁.Perm l₂) :
    l₁.Nodup → ∀ {f : Langlands.GeneralLinear N F → ℂ},
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
      iteratedRightDerivative F (l₁.flatMap W) f = iteratedRightDerivative F (l₂.flatMap W) f := by
  induction hp with
  | nil => intro _ _ _; rfl
  | cons x _ ih =>
    intro hn f hf
    simp only [List.flatMap_cons, iteratedRightDerivative_append]
    rw [ih (List.nodup_cons.mp hn).2 hf]
  | swap x y l =>
    intro hn f hf
    have hyx : y ≠ x := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
    simp only [List.flatMap_cons, ← List.append_assoc]
    rw [iteratedRightDerivative_append _ (W y ++ W x), iteratedRightDerivative_append _ (W x ++ W y),
      iteratedRightDerivative_append_comm (W y) (W x) (hW y x hyx)
        (contMDiff_iteratedRightDerivative hf _)]
  | trans h₁ _ ih₁ ih₂ =>
    intro hn f hf
    rw [ih₁ hn hf, ih₂ (h₁.nodup_iff.mp hn) hf]

/-- Conjugating the letters of a block Levi word of `B` by `w_σ` gives, up to reordering commuting
blocks, the block Levi word of `σB` for the permuted family of words. -/
theorem iteratedRightDerivative_map_leviWord (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (Dw : ∀ i : Fin B.length, List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    iteratedRightDerivative F ((leviWord B Dw).map fun X =>
        ((weylRepresentative F B σ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
          (((weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F) :
            Matrix (Fin N) (Fin N) F)) f =
      iteratedRightDerivative F (leviWord (permutedShape B σ) fun i => Dw (σ⁻¹ i)) f := by
  set w := weylRepresentative F B σ
  set W : Fin B.length → List (Matrix (Fin N) (Fin N) F) := fun i =>
    (Dw i).map fun Y => (w : Matrix (Fin N) (Fin N) F) * blockLieEmbedding B i Y *
      ((w⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) with hWdef
  have hword : (leviWord B Dw).map (fun X => (w : Matrix (Fin N) (Fin N) F) * X *
      ((w⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) =
      (List.finRange B.length).flatMap W := by
    rw [leviWord, List.map_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    rfl
  have hW : ∀ a b, a ≠ b → ∀ X ∈ W a, ∀ Y ∈ W b, X * Y = Y * X := by
    intro a b hab X hX Y hY
    obtain ⟨X₁, -, rfl⟩ := List.mem_map.mp hX
    obtain ⟨Y₁, -, rfl⟩ := List.mem_map.mp hY
    have h1 := blockLieEmbedding_mul_of_ne B hab X₁ Y₁
    have h2 := blockLieEmbedding_mul_of_ne B (Ne.symm hab) Y₁ X₁
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (blockLieEmbedding B a X₁), ← mul_assoc (blockLieEmbedding B b Y₁), h1, h2]
  have hperm : (List.finRange B.length).Perm ((List.finRange B.length).map ⇑(σ⁻¹)) :=
    (Equiv.Perm.map_finRange_perm σ⁻¹).symm
  rw [hword, iteratedRightDerivative_flatMap_perm W hW hperm (List.nodup_finRange _) hf,
    List.flatMap_map]
  congr 2
  funext i
  simp only [hWdef]
  congr 1
  funext Y
  exact weylRepresentative_conj_blockLieEmbedding B σ i Y

end Langlands.NormalizedIntertwining.Archimedean
