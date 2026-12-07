import Langlands.BaseChange.CyclicInductionSplitLevi
import Langlands.BaseChange.CyclicInductionAlgebraRestrictionGeometry

/-! # Block coordinates for a cyclic algebra that is a product of fields -/

noncomputable section

open scoped BigOperators

namespace Langlands.BaseChange

open Module Langlands.JacquetLanglands
open Langlands.GeneralLinear (BlockShape)

universe u v w

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {E' : Type w} [Field E'] [Algebra F E'] {m p q d : ℕ}

variable (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m p hm

/-- The block coordinates `GL_m(E) ≃ GL_m(E')^p` defined by an `F`-algebra isomorphism
`c : E ≃ E'^p`: the block `k` of `γ` applies the `k`-th coordinate of `c` to the entries. -/
def compositeBlockEquiv (c : E ≃ₐ[F] (Fin p → E')) :
    GeneralLinear m E ≃* (B).Levi E' :=
  (Units.mapEquiv (c.toRingEquiv.mapMatrix.trans Matrix.piRingEquiv).toMulEquiv).trans
    MulEquiv.piUnits

@[simp]
theorem compositeBlockEquiv_apply_apply (c : E ≃ₐ[F] (Fin p → E'))
    (γ : GeneralLinear m E) (k : Fin p) (a b : Fin m) :
    (compositeBlockEquiv hm c γ k : Matrix (Fin m) (Fin m) E') a b = c (γ a b) k :=
  rfl

/-- The `F`-linear coordinates `E^m ≃ E'^{mp}` attached to `c`: the coordinate of the block
`k` and row `a` is the `k`-th coordinate of `c` applied to the `a`-th entry. -/
def compositeVectorEquiv (c : E ≃ₐ[F] (Fin p → E')) :
    (Fin m → E) ≃ₗ[F] (Fin (m * p) → E') where
  toFun v j := c (v ((B).indexEquiv.symm j).2) ((B).indexEquiv.symm j).1
  invFun w a := c.symm fun k => w ((B).indexEquiv ⟨k, a⟩)
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, map_add]
  map_smul' t v := by
    funext j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
  left_inv v := by
    funext a
    simp only [Equiv.symm_apply_apply]
    exact c.symm_apply_apply (v a)
  right_inv w := by
    funext j
    obtain ⟨⟨k, a⟩, rfl⟩ := (B).indexEquiv.surjective j
    simp only [Equiv.symm_apply_apply, AlgEquiv.apply_symm_apply]

theorem compositeVectorEquiv_index (c : E ≃ₐ[F] (Fin p → E'))
    (v : Fin m → E) (k : Fin p) (a : Fin m) :
    compositeVectorEquiv hm c v ((B).indexEquiv ⟨k, a⟩) = c (v a) k := by
  change c (v ((B).indexEquiv.symm ((B).indexEquiv ⟨k, a⟩)).2)
    ((B).indexEquiv.symm ((B).indexEquiv ⟨k, a⟩)).1 = _
  rw [Equiv.symm_apply_apply]

theorem leviEmbedding_indexEquiv {n : ℕ} {R : Type*} [CommRing R] (C : BlockShape n)
    (x : C.Levi R) (i j : C.Index) :
    (C.leviEmbedding R x : Matrix (Fin n) (Fin n) R) (C.indexEquiv i) (C.indexEquiv j) =
      Matrix.blockDiagonal' (fun k => ((x k : GeneralLinear (C.size k) R) :
        Matrix (Fin (C.size k)) (Fin (C.size k)) R)) i j := by
  change Matrix.blockDiagonal' (fun k => (x k).val)
    (C.indexEquiv.symm (C.indexEquiv i)) (C.indexEquiv.symm (C.indexEquiv j)) = _
  simp only [Equiv.symm_apply_apply]

/-- The coordinates intertwine `γ` with the block diagonal element of its blocks. -/
theorem compositeVectorEquiv_mulVec (c : E ≃ₐ[F] (Fin p → E'))
    (γ : GeneralLinear m E) (v : Fin m → E) :
    compositeVectorEquiv hm c ((γ : Matrix (Fin m) (Fin m) E).mulVec v) =
      (((B).leviEmbedding E' (compositeBlockEquiv hm c γ) :
        Matrix (Fin (m * p)) (Fin (m * p)) E').mulVec (compositeVectorEquiv hm c v)) := by
  classical
  funext j
  obtain ⟨⟨k, a⟩, rfl⟩ := (B).indexEquiv.surjective j
  rw [compositeVectorEquiv_index]
  simp only [Matrix.mulVec, dotProduct]
  rw [← (B).indexEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [leviEmbedding_indexEquiv, Matrix.blockDiagonal'_apply_eq,
      compositeBlockEquiv_apply_apply, map_sum, map_mul, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun x _ => congrArg _ (compositeVectorEquiv_index hm c v k x).symm
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [leviEmbedding_indexEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

set_option maxHeartbeats 1500000 in
/-- Over an algebra `E ≅ E'^p`, one lower conjugator identifies the restriction embedding
`GL_m(E) → GL_{md}(F)` in any basis with the restriction `GL_{mp}(E') → GL_{mpq}(F)` of the
block diagonal embedding of the blocks `GL_m(E')^p`. It works for every upper point. -/
theorem exists_conj_algebraRestrictionEmbedding_composite (c : E ≃ₐ[F] (Fin p → E'))
    (b : Basis (Fin d) F E) (b' : Basis (Fin q) F E') (h : m * p * q = m * d) :
    ∃ x : GeneralLinear (m * d) F, ∀ γ : GeneralLinear m E,
      algebraRestrictionEmbedding b m γ =
        x * GeneralLinear.reindex (finCongr h) (algebraRestrictionEmbedding b' (m * p)
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) * x⁻¹ := by
  classical
  let Φ := compositeVectorEquiv hm c
  let col := algebraRestrictionColumnBasis b m
  let col' := algebraRestrictionColumnBasis b' (m * p)
  let c₀ := col'.map Φ.symm
  let c' := c₀.reindex (finCongr h)
  let x : GeneralLinear (m * d) F :=
    ⟨col.toMatrix c', c'.toMatrix col, Basis.toMatrix_mul_toMatrix_flip _ _,
      Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨x, fun γ => ?_⟩
  let M := (B).leviEmbedding E' (compositeBlockEquiv hm c γ)
  let A := (Matrix.toLinAlgEquiv' γ.val).restrictScalars F
  let A' := (Matrix.toLinAlgEquiv' M.val).restrictScalars F
  have hconj : ∀ w, Φ (A (Φ.symm w)) = A' w := by
    intro w
    have hw := compositeVectorEquiv_mulVec hm c γ (Φ.symm w)
    change Φ ((γ : Matrix (Fin m) (Fin m) E).mulVec (Φ.symm w)) = (M.val).mulVec w
    rw [hw]
    change (M.val).mulVec (Φ (Φ.symm w)) = _
    rw [LinearEquiv.apply_symm_apply]
  have h₁ : (algebraRestrictionEmbedding b' (m * p) M).val = LinearMap.toMatrix col' col' A' :=
    (algebraRestrictionMatrixAlgHom_eq_toMatrix b' M.val).trans
      (AuxiliaryTransfer.toMatrixAlgEquiv_eq_toMatrix col' A')
  have h₀ : LinearMap.toMatrix c₀ c₀ A = (algebraRestrictionEmbedding b' (m * p) M).val := by
    rw [h₁]
    ext i j
    simp only [LinearMap.toMatrix_apply, c₀, Basis.map_apply, Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    rw [hconj]
  have hReindex : LinearMap.toMatrix c' c' A =
      Matrix.reindex (finCongr h) (finCongr h) (LinearMap.toMatrix c₀ c₀ A) := by
    ext i j
    simp only [c', LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  have hM : LinearMap.toMatrix c' c' A =
      (GeneralLinear.reindex (finCongr h) (algebraRestrictionEmbedding b' (m * p) M)).val := by
    rw [hReindex, h₀]
    rfl
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← hM]
  change algebraRestrictionMatrixAlgHom b m γ.val =
    col.toMatrix c' * LinearMap.toMatrix c' c' A * c'.toMatrix col
  rw [algebraRestrictionMatrixAlgHom_eq_toMatrix, AuxiliaryTransfer.toMatrixAlgEquiv_eq_toMatrix]
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _).symm

end Langlands.BaseChange
