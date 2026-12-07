import Langlands.BaseChange.CyclicInductionCompositeCoordinates
import Langlands.Group.GL.IntegralSubgroup

/-! # An integral conjugator for the block coordinates of a product algebra -/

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

/-- The change of basis from the restriction coordinates of `E^m` along `b` to the coordinates
obtained from the restriction coordinates of `E'^{mp}` along `b'` through `c : E ≃ E'^p`. -/
def compositeConjugator (c : E ≃ₐ[F] (Fin p → E')) (b : Basis (Fin d) F E)
    (b' : Basis (Fin q) F E') (h : m * p * q = m * d) : GeneralLinear (m * d) F :=
  ⟨(algebraRestrictionColumnBasis b m).toMatrix
      (((algebraRestrictionColumnBasis b' (m * p)).map (compositeVectorEquiv hm c).symm).reindex
        (finCongr h)),
    (((algebraRestrictionColumnBasis b' (m * p)).map (compositeVectorEquiv hm c).symm).reindex
        (finCongr h)).toMatrix (algebraRestrictionColumnBasis b m),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩

set_option maxHeartbeats 1500000 in
/-- `compositeConjugator` conjugates the restriction embedding `GL_m(E) → GL_{md}(F)` along `b`
to the restriction along `b'` of the block diagonal embedding of the blocks `GL_m(E')^p`. -/
theorem algebraRestrictionEmbedding_eq_compositeConjugator (c : E ≃ₐ[F] (Fin p → E'))
    (b : Basis (Fin d) F E) (b' : Basis (Fin q) F E') (h : m * p * q = m * d)
    (γ : GeneralLinear m E) :
    algebraRestrictionEmbedding b m γ =
      compositeConjugator hm c b b' h * GeneralLinear.reindex (finCongr h)
        (algebraRestrictionEmbedding b' (m * p)
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) *
        (compositeConjugator hm c b b' h)⁻¹ := by
  classical
  let Φ := compositeVectorEquiv hm c
  let col := algebraRestrictionColumnBasis b m
  let col' := algebraRestrictionColumnBasis b' (m * p)
  let c₀ := col'.map Φ.symm
  let c' := c₀.reindex (finCongr h)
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

/-- The coordinates of a basis vector in its own basis lie in every subring. -/
theorem basis_repr_self_mem {ι R M : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M]
    [Module R M] (O : Subring R) (e : Basis ι R M) (i j : ι) : e.repr (e i) j ∈ O := by
  rw [Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact O.one_mem
  · exact O.zero_mem

/-- **Integrality of the conjugator.** Let `O ⊆ F` and `O' ⊆ E'` be subrings. If an element of
`E'` lies in `O'` exactly when its `b'`-coordinates lie in `O`, and an element of `E` has
`b`-coordinates in `O` exactly when all its `c`-coordinates lie in `O'`, then
`compositeConjugator` and its inverse have entries in `O`. -/
theorem compositeConjugator_mem_integralSubgroup (O : Subring F) (O' : Subring E')
    (c : E ≃ₐ[F] (Fin p → E')) (b : Basis (Fin d) F E) (b' : Basis (Fin q) F E')
    (h : m * p * q = m * d)
    (hb : ∀ y : E, (∀ i, b.repr y i ∈ O) ↔ ∀ k, c y k ∈ O')
    (hb' : ∀ z : E', z ∈ O' ↔ ∀ i, b'.repr z i ∈ O) :
    compositeConjugator hm c b b' h ∈ GeneralLinearGroup.integralSubgroup (Fin (m * d)) O := by
  classical
  let Φ := compositeVectorEquiv hm c
  let col := algebraRestrictionColumnBasis b m
  let col' := algebraRestrictionColumnBasis b' (m * p)
  have hcol : ∀ y : Fin m → E, (∀ i, col.repr y i ∈ O) ↔ ∀ a k, c (y a) k ∈ O' := by
    intro y
    constructor
    · intro hy a
      refine (hb (y a)).mp fun j => ?_
      have := hy (finProdFinEquiv (a, j))
      simpa [col, algebraRestrictionColumnBasis, Basis.smulTower'_repr] using this
    · intro hy i
      obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective i
      have := (hb (y a)).mpr (hy a) j
      simpa [col, algebraRestrictionColumnBasis, Basis.smulTower'_repr] using this
  have hcol' : ∀ w : Fin (m * p) → E', (∀ i, col'.repr w i ∈ O) ↔ ∀ j, w j ∈ O' := by
    intro w
    constructor
    · intro hw j
      refine (hb' (w j)).mpr fun k => ?_
      have := hw (finProdFinEquiv (j, k))
      simpa [col', algebraRestrictionColumnBasis, Basis.smulTower'_repr] using this
    · intro hw i
      obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
      have := (hb' (w j)).mp (hw j) k
      simpa [col', algebraRestrictionColumnBasis, Basis.smulTower'_repr] using this
  have hΦ : ∀ y : Fin m → E, (∀ a k, c (y a) k ∈ O') ↔ ∀ j, Φ y j ∈ O' := by
    intro y
    constructor
    · intro hy j
      obtain ⟨⟨k, a⟩, rfl⟩ := (B).indexEquiv.surjective j
      rw [compositeVectorEquiv_index]
      exact hy a k
    · intro hy a k
      rw [← compositeVectorEquiv_index hm c y k a]
      exact hy _
  rw [GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · intro i j
    have hx : (compositeConjugator hm c b b' h : Matrix (Fin (m * d)) (Fin (m * d)) F) i j =
        col.repr (Φ.symm (col' ((finCongr h).symm j))) i := by
      simp only [compositeConjugator, Basis.toMatrix_apply, Basis.reindex_apply, Basis.map_apply]
      rfl
    rw [hx]
    refine (hcol _).mpr ((hΦ _).mpr ?_) i
    rw [LinearEquiv.apply_symm_apply]
    exact (hcol' _).mp fun r => basis_repr_self_mem O col' _ r
  · intro i j
    change col'.repr (Φ (col j)) ((finCongr h).symm i) ∈ O
    refine (hcol' _).mpr ((hΦ _).mp ((hcol _).mp fun r => basis_repr_self_mem O col j r)) _

/-- Over an algebra `E ≅ E'^p` with integral bases, the conjugator identifying the restriction
embedding along `b` with the restriction along `b'` of the block diagonal embedding can be taken
with entries and inverse entries in `O`. -/
theorem exists_integral_conj_algebraRestrictionEmbedding_composite (O : Subring F)
    (O' : Subring E') (c : E ≃ₐ[F] (Fin p → E')) (b : Basis (Fin d) F E)
    (b' : Basis (Fin q) F E') (h : m * p * q = m * d)
    (hb : ∀ y : E, (∀ i, b.repr y i ∈ O) ↔ ∀ k, c y k ∈ O')
    (hb' : ∀ z : E', z ∈ O' ↔ ∀ i, b'.repr z i ∈ O) :
    ∃ x ∈ GeneralLinearGroup.integralSubgroup (Fin (m * d)) O, ∀ γ : GeneralLinear m E,
      algebraRestrictionEmbedding b m γ =
        x * GeneralLinear.reindex (finCongr h) (algebraRestrictionEmbedding b' (m * p)
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) * x⁻¹ :=
  ⟨compositeConjugator hm c b b' h, compositeConjugator_mem_integralSubgroup hm O O' c b b' h hb hb',
    algebraRestrictionEmbedding_eq_compositeConjugator hm c b b' h⟩

/-- Integral conjugator for the block coordinates (Henniart–Herb §7.8). Let `E` be an
`F`-algebra with an `F`-algebra isomorphism `c : E ≃ E'^p` onto a power of a field `E'`, and let
`b`, `b'` be bases of `E` and `E'` over `F`. Let `O ⊆ F` and `O' ⊆ E'` be subrings such that `b'`
is a basis of `O'` over `O` and `b` is a basis over `O` of the elements of `E` all of whose
coordinates lie in `O'`. Then the restriction embedding `GL_m(E) → GL_{md}(F)` along `b` is
conjugate to the restriction along `b'` of the block diagonal embedding `GL_m(E')^p → GL_{mp}(E')`
by a matrix which, together with its inverse, has entries in `O`. -/
def CyclicInductionCompositeIntegralConjugatorStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [CommRing E] [Algebra F E] (E' : Type w) [Field E']
    [Algebra F E'] (m p q d : ℕ) (hm : 0 < m) (O : Subring F) (O' : Subring E')
    (c : E ≃ₐ[F] (Fin p → E')) (b : Basis (Fin d) F E) (b' : Basis (Fin q) F E')
    (h : m * p * q = m * d),
    (∀ y : E, (∀ i, b.repr y i ∈ O) ↔ ∀ k, c y k ∈ O') →
    (∀ z : E', z ∈ O' ↔ ∀ i, b'.repr z i ∈ O) →
    ∃ x ∈ GeneralLinearGroup.integralSubgroup (Fin (m * d)) O, ∀ γ : GeneralLinear m E,
      algebraRestrictionEmbedding b m γ =
        x * GeneralLinear.reindex (finCongr h) (algebraRestrictionEmbedding b' (m * p)
          ((cyclicInductionSplitBlockShape m p hm).leviEmbedding E'
            (compositeBlockEquiv hm c γ))) * x⁻¹

/-- Proof of `CyclicInductionCompositeIntegralConjugatorStatement` by
`exists_integral_conj_algebraRestrictionEmbedding_composite`. -/
theorem cyclicInductionCompositeIntegralConjugator :
    CyclicInductionCompositeIntegralConjugatorStatement.{u, v, w} := by
  intro F _ E _ _ E' _ _ m p q d hm O O' c b b' h hb hb'
  exact exists_integral_conj_algebraRestrictionEmbedding_composite hm O O' c b b' h hb hb'

end Langlands.BaseChange
