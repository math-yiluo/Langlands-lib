import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-! # Block conjugation from a coprime factorization of an annihilating polynomial

Let `A ∈ GL_n(K)` be annihilated by a product of pairwise coprime polynomials `Q_i`, indexed
by a finite linear order. The kernels of the `Q_i(A)` decompose `Kⁿ`; listing the nonzero
kernels in order gives a block shape `B` and a conjugate of `A` in the block Levi whose
`j`-th block is annihilated by the corresponding `Q_i`. If moreover each `Q_i` splits with
distinct roots over an extension `L` of `K`, an element of the block Levi over `L`
diagonalizes this conjugate, with the diagonal entries of the `j`-th block roots of the
corresponding `Q_i`.  See the paired Markdown.
-/

noncomputable section

open Polynomial Module Function

namespace Langlands.Jacquet

open Langlands.GeneralLinear

universe u v w

section Kernel

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- For pairwise coprime polynomials, the kernel of the product evaluated at `T` is the sum of
the kernels of the factors. -/
theorem ker_aeval_prod_eq_iSup {ι : Type w} [DecidableEq ι] (T : Module.End K V)
    (Q : ι → K[X]) (s : Finset ι) (hQ : (s : Set ι).Pairwise (IsCoprime on Q)) :
    LinearMap.ker (aeval T (∏ i ∈ s, Q i)) = ⨆ i ∈ s, LinearMap.ker (aeval T (Q i)) := by
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id, LinearMap.ker_id]
  | insert a s ha ih =>
    have hs : (s : Set ι).Pairwise (IsCoprime on Q) :=
      hQ.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hcop : IsCoprime (Q a) (∏ i ∈ s, Q i) :=
      IsCoprime.prod_right fun i hi =>
        hQ (Finset.mem_coe.2 (Finset.mem_insert_self a s))
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop, ih hs,
      Finset.iSup_insert]

/-- Pairwise coprime polynomials whose product annihilates `T` decompose the space as the
internal direct sum of the kernels of the factors evaluated at `T`. -/
theorem isInternal_ker_aeval {ι : Type w} [Fintype ι] [DecidableEq ι] (T : Module.End K V)
    (Q : ι → K[X]) (hQ : Pairwise (IsCoprime on Q)) (hT : aeval T (∏ i, Q i) = 0) :
    DirectSum.IsInternal fun i => LinearMap.ker (aeval T (Q i)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    have h : (⨆ (j) (_ : j ≠ i), LinearMap.ker (aeval T (Q j))) =
        LinearMap.ker (aeval T (∏ j ∈ Finset.univ.erase i, Q j)) := by
      rw [ker_aeval_prod_eq_iSup T Q _ (fun a _ b _ hab => hQ hab)]
      simp [Finset.mem_erase]
    rw [h]
    exact disjoint_ker_aeval_of_isCoprime T
      (IsCoprime.prod_right fun j hj => hQ (Finset.ne_of_mem_erase hj).symm)
  · have h := ker_aeval_prod_eq_iSup T Q Finset.univ (fun a _ b _ hab => hQ hab)
    rw [hT, LinearMap.ker_zero] at h
    simpa using h.symm

/-- The kernel of a polynomial evaluated at `T` is invariant under `T`. -/
theorem apply_mem_ker_aeval (T : Module.End K V) (p : K[X]) {v : V}
    (hv : v ∈ LinearMap.ker (aeval T p)) : T v ∈ LinearMap.ker (aeval T p) := by
  rw [LinearMap.mem_ker] at hv ⊢
  have hc : aeval T p * T = T * aeval T p := by
    simpa only [map_mul, aeval_X] using congrArg (aeval T) (mul_comm p X)
  rw [← Module.End.mul_apply, hc, Module.End.mul_apply, hv, map_zero]

/-- An internal direct sum decomposition indexed by a finite linear order: listing the
nonzero summands in order gives a block shape and an adapted basis, whose vectors in the
`j`-th block lie in the `j`-th nonzero summand. -/
theorem exists_blockShape_basis {ι : Type w} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    [FiniteDimensional K V]
    {W : ι → Submodule K V} (hW : DirectSum.IsInternal W) {n : ℕ} (hn : finrank K V = n) :
    ∃ (B : BlockShape n) (σ : Fin B.length → ι) (b : Basis (Fin n) K V), StrictMono σ ∧
      (∀ x, b x ∈ W (σ (B.coordinateBlock x))) ∧
      ∀ x y, B.coordinateBlock y ≠ B.coordinateBlock x →
        ∀ v ∈ W (σ (B.coordinateBlock x)), b.repr v y = 0 := by
  classical
  let d : ι → ℕ := fun i => finrank K (W i)
  let s : Finset ι := Finset.univ.filter fun i => d i ≠ 0
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let σ : Fin s.card → ι := fun j => (e j : ι)
  have hσ : StrictMono σ := fun a b hab => Subtype.coe_lt_coe.2 (e.strictMono hab)
  let c := hW.collectedBasis fun i => Module.finBasis K (W i)
  have hsum : ∑ j, d (σ j) = n := by
    have hc := Module.finrank_eq_card_basis c
    rw [Fintype.card_sigma] at hc
    rw [← hn, hc]
    calc ∑ j, d (σ j) = ∑ i : s, d i := Equiv.sum_comp e.toEquiv (fun i : s => d i)
      _ = ∑ i ∈ s, d i := Finset.sum_coe_sort s d
      _ = ∑ i, d i := Finset.sum_filter_ne_zero _
      _ = ∑ i, Fintype.card (Fin (finrank K (W i))) := by simp [d]
  let B : BlockShape n :=
    { length := s.card
      size := fun j => d (σ j)
      positive := fun j => Nat.pos_of_ne_zero (Finset.mem_filter.1 (e j).2).2
      sum_eq := hsum }
  let τ₁ : B.Index ≃ Σ i : s, Fin (d i) :=
    Equiv.sigmaCongrLeft (β := fun i : s => Fin (d i)) e.toEquiv
  let τ₂ : (Σ i : s, Fin (d i)) ≃ Σ i, Fin (finrank K (W i)) :=
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun q =>
        ⟨⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Fin.pos q.2).ne'⟩⟩, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let τ := τ₁.trans τ₂
  have hτ : ∀ p : B.Index, (τ p).1 = σ p.1 := fun _ => rfl
  let b : Basis (Fin n) K V := (c.reindex τ.symm).reindex B.indexEquiv
  have hb : ∀ x, b x = c (τ (B.indexEquiv.symm x)) := by
    intro x
    simp only [b, Basis.reindex_apply, Equiv.symm_symm]
  have hbr : ∀ v x, b.repr v x = c.repr v (τ (B.indexEquiv.symm x)) := by
    intro v x
    simp only [b, Basis.repr_reindex_apply, Equiv.symm_symm]
  refine ⟨B, σ, b, hσ, fun x => ?_, fun x y hxy v hv => ?_⟩
  · rw [hb]
    have := hW.collectedBasis_mem (fun i => Module.finBasis K (W i)) (τ (B.indexEquiv.symm x))
    rwa [hτ] at this
  · rw [hbr]
    have hne : σ (B.coordinateBlock x) ≠ (τ (B.indexEquiv.symm y)).1 := by
      rw [hτ]
      exact fun h => hxy (hσ.injective h).symm
    exact hW.collectedBasis_repr_of_mem_ne (fun i => Module.finBasis K (W i)) hne hv

end Kernel

section Matrix

variable {K : Type u} [Field K]

/-- The matrix whose columns are the vectors of a basis `b` of `Kⁿ` conjugates `A` to the
matrix of `A` in the basis `b`. -/
theorem exists_conj_eq_toMatrixAlgEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (b : Basis (Fin n) K (Fin n → K)) :
    ∃ P : GeneralLinear n K, ((P⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) * A * P =
      LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' A) := by
  refine ⟨⟨(Pi.basisFun K (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun K (Fin n)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b
    (Pi.basisFun K (Fin n)) b (Pi.basisFun K (Fin n)) (Matrix.toLin' A)
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h
  exact h

/-- Polynomials evaluated at a block diagonal matrix have the evaluations at the blocks as
their diagonal blocks. -/
theorem aeval_leviEmbedding_apply_same {n : ℕ} (B : BlockShape n) (m : B.Levi K) (p : K[X])
    (i : Fin B.length) (a b : Fin (B.size i)) :
    aeval (B.leviEmbedding K m : Matrix (Fin n) (Fin n) K) p (B.index i a) (B.index i b) =
      aeval ((m i : GeneralLinear (B.size i) K) : Matrix (Fin (B.size i)) (Fin (B.size i)) K)
        p a b := by
  simp only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow,
    B.leviEmbedding_apply_same, Pi.pow_apply]

/-- Evaluating the image of a polynomial at the image of a matrix is the image of the
evaluation. -/
theorem aeval_map_matrix {L : Type v} [Field L] (φ : K →+* L) {ι : Type w} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι K) (p : K[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  rw [aeval_def, aeval_def, eval₂_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    hom_eval₂]
  congr 1
  ext a i j
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> simp

/-- The coefficient map commutes with the block Levi embedding. -/
theorem map_leviEmbedding {L : Type v} [Field L] (φ : K →+* L) {n : ℕ} (B : BlockShape n)
    (m : B.Levi K) :
    Matrix.GeneralLinearGroup.map φ (B.leviEmbedding K m) =
      B.leviEmbedding L (fun j => Matrix.GeneralLinearGroup.map φ (m j)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x z
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := B.indexEquiv.surjective z
  change Matrix.GeneralLinearGroup.map φ (B.leviEmbedding K m) (B.index i a) (B.index j c) =
    B.leviEmbedding L (fun j => Matrix.GeneralLinearGroup.map φ (m j)) (B.index i a)
      (B.index j c)
  rw [Matrix.GeneralLinearGroup.map_apply]
  by_cases hij : i = j
  · subst hij
    rw [B.leviEmbedding_apply_same, B.leviEmbedding_apply_same,
      Matrix.GeneralLinearGroup.map_apply]
  · rw [B.leviEmbedding_apply_ne K m a c hij, B.leviEmbedding_apply_ne L _ a c hij, map_zero]

/-- Block diagonal matrices of diagonal blocks are diagonal. -/
theorem leviEmbedding_diagonalUnits {n : ℕ} (B : BlockShape n)
    (e : ∀ j, Fin (B.size j) → Kˣ) :
    B.leviEmbedding K (fun j => Iwasawa.diagonalUnits (e j)) =
      Iwasawa.diagonalUnits fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2 := by
  apply Matrix.GeneralLinearGroup.ext
  intro x z
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := B.indexEquiv.surjective z
  change B.leviEmbedding K (fun j => Iwasawa.diagonalUnits (e j)) (B.index i a) (B.index j c) =
    ((Iwasawa.diagonalUnits fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2 :
      GeneralLinear n K) : Matrix (Fin n) (Fin n) K) (B.indexEquiv ⟨i, a⟩) (B.indexEquiv ⟨j, c⟩)
  rw [Iwasawa.diagonalUnits_val]
  by_cases hij : i = j
  · subst hij
    rw [B.leviEmbedding_apply_same]
    change ((Iwasawa.diagonalUnits (e i) : GeneralLinear (B.size i) K) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) K) a c = _
    rw [Iwasawa.diagonalUnits_val]
    by_cases hac : a = c
    · subst hac
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
    · rw [Matrix.diagonal_apply_ne _ hac, Matrix.diagonal_apply_ne]
      intro h
      exact hac ((B.index i).injective h)
  · rw [B.leviEmbedding_apply_ne K _ a c hij, Matrix.diagonal_apply_ne]
    intro h
    exact hij (congrArg Sigma.fst (B.indexEquiv.injective h))

end Matrix

section Conjugation

variable {K : Type u} [Field K]

/-- A matrix annihilated by a product of pairwise coprime polynomials indexed by a finite
linear order is conjugate to a block diagonal matrix: the blocks correspond, in increasing
order, to the factors with nonzero kernel, and each block is annihilated by its factor. -/
theorem exists_conj_leviEmbedding_of_isCoprime {n : ℕ} {ι : Type w} [Fintype ι]
    [LinearOrder ι] (A : GeneralLinear n K) (Q : ι → K[X]) (hQ : Pairwise (IsCoprime on Q))
    (hA : aeval (A : Matrix (Fin n) (Fin n) K) (∏ i, Q i) = 0) :
    ∃ (B : BlockShape n) (σ : Fin B.length → ι) (P : GeneralLinear n K) (m : B.Levi K),
      StrictMono σ ∧ P⁻¹ * A * P = B.leviEmbedding K m ∧
      ∀ j, aeval ((m j : GeneralLinear (B.size j) K) :
        Matrix (Fin (B.size j)) (Fin (B.size j)) K) (Q (σ j)) = 0 := by
  classical
  let T : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' (A : Matrix (Fin n) (Fin n) K)
  have hT : aeval T (∏ i, Q i) = 0 := by
    simp only [T, aeval_algHom_apply, hA, map_zero]
  obtain ⟨B, σ, b, hσ, hmem, hrepr⟩ :=
    exists_blockShape_basis (isInternal_ker_aeval T Q hQ hT) (Module.finrank_fin_fun K)
  obtain ⟨P, hP⟩ := exists_conj_eq_toMatrixAlgEquiv (A : Matrix (Fin n) (Fin n) K) b
  have hP' : ((P⁻¹ * A * P : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) =
      LinearMap.toMatrixAlgEquiv b T := by
    rw [Units.val_mul, Units.val_mul]
    exact hP
  have hlevi : P⁻¹ * A * P ∈ B.leviSubgroup K := by
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro x z hxz
    change ((P⁻¹ * A * P : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) x z = 0
    rw [hP', LinearMap.toMatrixAlgEquiv_apply]
    exact hrepr z x hxz _ (apply_mem_ker_aeval T _ (hmem z))
  obtain ⟨m, hm⟩ := hlevi
  refine ⟨B, σ, P, m, hσ, hm.symm, fun j => ?_⟩
  ext a c
  have hentry := aeval_leviEmbedding_apply_same B m (Q (σ j)) j a c
  rw [hm, hP', aeval_algHom_apply, LinearMap.toMatrixAlgEquiv_apply] at hentry
  have hv := hmem (B.index j c)
  rw [B.coordinateBlock_index_eq] at hv
  rw [LinearMap.mem_ker.1 hv, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hentry
  rw [Matrix.zero_apply, ← hentry]

/-- A matrix annihilated by a nonzero split polynomial with distinct roots is conjugate to a
diagonal matrix whose entries are roots of the polynomial. -/
theorem exists_conj_diagonal_of_splits {k : ℕ} (N : GeneralLinear k K) (Q : K[X])
    (hQ : Q ≠ 0) (hsplit : Q.Splits) (hnodup : Q.roots.Nodup)
    (hN : aeval (N : Matrix (Fin k) (Fin k) K) Q = 0) :
    ∃ (P : GeneralLinear k K) (d : Fin k → Kˣ),
      P⁻¹ * N * P = Iwasawa.diagonalUnits d ∧ ∀ x, Q.IsRoot (d x : K) := by
  classical
  let s := Q.roots.toFinset
  have hcop : Pairwise (IsCoprime on fun i : s => X - C (i : K)) :=
    pairwise_coprime_X_sub_C Subtype.val_injective
  have hprod : ∏ i : s, (X - C (i : K)) = (Q.roots.map (X - C ·)).prod := by
    rw [Finset.prod_coe_sort s (fun r => X - C r), Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
  have hA : aeval (N : Matrix (Fin k) (Fin k) K) (∏ i : s, (X - C (i : K))) = 0 := by
    have h := congrArg (aeval (N : Matrix (Fin k) (Fin k) K)) hsplit.eq_prod_roots
    rw [hN, map_mul, aeval_C, ← hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (leadingCoeff_ne_zero.2 hQ)
  let T : Module.End K (Fin k → K) := Matrix.toLinAlgEquiv' (N : Matrix (Fin k) (Fin k) K)
  have hT : aeval T (∏ i : s, (X - C (i : K))) = 0 := by
    simp only [T, aeval_algHom_apply, hA, map_zero]
  let _ : LinearOrder s := LinearOrder.lift' (Fintype.equivFin s) (Fintype.equivFin s).injective
  obtain ⟨B, σ, b, -, hmem, -⟩ := exists_blockShape_basis
    (isInternal_ker_aeval T (fun i : s => X - C (i : K)) hcop hT) (Module.finrank_fin_fun K)
  let r : Fin k → K := fun x => (σ (B.coordinateBlock x) : K)
  have hTb : ∀ x, T (b x) = r x • b x := by
    intro x
    have h := LinearMap.mem_ker.1 (hmem x)
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
      Module.algebraMap_end_apply] at h
    exact h
  have hdiag : LinearMap.toMatrixAlgEquiv b T = Matrix.diagonal r := by
    ext y x
    rw [LinearMap.toMatrixAlgEquiv_apply, hTb, map_smul, b.repr_self]
    by_cases hxy : y = x
    · subst hxy
      simp
    · simp [Matrix.diagonal_apply_ne _ hxy, Ne.symm hxy]
  obtain ⟨P, hP⟩ := exists_conj_eq_toMatrixAlgEquiv (N : Matrix (Fin k) (Fin k) K) b
  have hP' : ((P⁻¹ * N * P : GeneralLinear k K) : Matrix (Fin k) (Fin k) K) =
      Matrix.diagonal r := by
    rw [Units.val_mul, Units.val_mul]
    exact hP.trans hdiag
  have hr : ∀ x, r x ≠ 0 := by
    intro x
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (P⁻¹ * N * P).isUnit
    rw [hP', Matrix.det_diagonal] at hu
    exact Finset.prod_ne_zero_iff.1 hu.ne_zero x (Finset.mem_univ x)
  refine ⟨P, fun x => Units.mk0 (r x) (hr x), ?_, fun x => ?_⟩
  · apply Units.ext
    rw [hP', Iwasawa.diagonalUnits_val]
    rfl
  · exact (mem_roots hQ).1 (Multiset.mem_toFinset.1 (σ (B.coordinateBlock x)).2)

/-- Let `A ∈ GL_n(K)` be annihilated by the product of pairwise coprime polynomials `Q_i`,
indexed by a finite linear order, whose images under `φ : K → L` are nonzero, split and have
distinct roots. Then a conjugate `P⁻¹AP` lies in the Levi of a block shape `B` whose blocks
correspond to an increasing sequence `σ` of indices, and an element `h` of the block Levi over
`L` diagonalizes its image, with diagonal entries in the `j`-th block roots of the image of
`Q (σ j)`. -/
theorem exists_conj_diagonal_of_isCoprime {L : Type v} [Field L] (φ : K →+* L) {n : ℕ}
    {ι : Type w} [Fintype ι] [LinearOrder ι] (A : GeneralLinear n K) (Q : ι → K[X])
    (hQ : Pairwise (IsCoprime on Q)) (hA : aeval (A : Matrix (Fin n) (Fin n) K) (∏ i, Q i) = 0)
    (hQ0 : ∀ i, Q i ≠ 0) (hsplit : ∀ i, ((Q i).map φ).Splits)
    (hnodup : ∀ i, ((Q i).map φ).roots.Nodup) :
    ∃ (B : BlockShape n) (σ : Fin B.length → ι) (P : GeneralLinear n K)
      (h : GeneralLinear n L) (d : Fin n → Lˣ),
      StrictMono σ ∧ P⁻¹ * A * P ∈ B.leviSubgroup K ∧ h ∈ B.leviSubgroup L ∧
      h⁻¹ * Matrix.GeneralLinearGroup.map φ (P⁻¹ * A * P) * h = Iwasawa.diagonalUnits d ∧
      ∀ x, ((Q (σ (B.coordinateBlock x))).map φ).IsRoot (d x : L) := by
  classical
  obtain ⟨B, σ, P, m, hσ, hPm, hm⟩ := exists_conj_leviEmbedding_of_isCoprime A Q hQ hA
  have hblock : ∀ j, ∃ (R : GeneralLinear (B.size j) L) (e : Fin (B.size j) → Lˣ),
      R⁻¹ * Matrix.GeneralLinearGroup.map φ (m j) * R = Iwasawa.diagonalUnits e ∧
        ∀ a, ((Q (σ j)).map φ).IsRoot (e a : L) := fun j =>
    exists_conj_diagonal_of_splits (Matrix.GeneralLinearGroup.map φ (m j)) ((Q (σ j)).map φ)
      ((Polynomial.map_ne_zero_iff φ.injective).2 (hQ0 (σ j))) (hsplit (σ j)) (hnodup (σ j))
      (by
        change aeval (((m j : GeneralLinear (B.size j) K) :
          Matrix (Fin (B.size j)) (Fin (B.size j)) K).map φ) _ = 0
        rw [aeval_map_matrix, hm j, Matrix.map_zero _ (map_zero φ)])
  choose R e hRe hroot using hblock
  refine ⟨B, σ, P, B.leviEmbedding L R,
    fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2, hσ, ⟨m, hPm.symm⟩, ⟨R, rfl⟩,
    ?_, fun x => hroot (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2⟩
  rw [hPm, map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul,
    ← leviEmbedding_diagonalUnits B e]
  exact congrArg (B.leviEmbedding L) (funext hRe)

end Conjugation

/-- Let `φ : K → L` be a homomorphism of fields and `A ∈ GL_n(K)`. Suppose `A` is annihilated
by the product of pairwise coprime polynomials `Q_i` over `K`, indexed by a finite linear
order, each nonzero and with image over `L` split with distinct roots. Then there are a block
shape `B` of `n`, a strictly increasing map `σ` from the blocks to the indices, `P ∈ GL_n(K)`
with `P⁻¹AP` in the block Levi over `K`, an element `h` of the block Levi over `L` and units
`d` with `h⁻¹ φ(P⁻¹AP) h = diag(d)`, such that every entry of `d` in the `j`-th block is a
root of the image of `Q (σ j)`. -/
def CoprimeBlockConjugationStatement : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] (φ : K →+* L) {n : ℕ} {ι : Type w}
    [Fintype ι] [LinearOrder ι] (A : GeneralLinear n K) (Q : ι → K[X]),
    Pairwise (IsCoprime on Q) → aeval (A : Matrix (Fin n) (Fin n) K) (∏ i, Q i) = 0 →
    (∀ i, Q i ≠ 0) → (∀ i, ((Q i).map φ).Splits) → (∀ i, ((Q i).map φ).roots.Nodup) →
    ∃ (B : BlockShape n) (σ : Fin B.length → ι) (P : GeneralLinear n K)
      (h : GeneralLinear n L) (d : Fin n → Lˣ),
      StrictMono σ ∧ P⁻¹ * A * P ∈ B.leviSubgroup K ∧ h ∈ B.leviSubgroup L ∧
      h⁻¹ * Matrix.GeneralLinearGroup.map φ (P⁻¹ * A * P) * h = Iwasawa.diagonalUnits d ∧
      ∀ x, ((Q (σ (B.coordinateBlock x))).map φ).IsRoot (d x : L)

/-- The coprime block conjugation holds. -/
theorem coprimeBlockConjugation : CoprimeBlockConjugationStatement.{u, v, w} := by
  intro K _ L _ φ n ι _ _ A Q hQ hA hQ0 hsplit hnodup
  exact exists_conj_diagonal_of_isCoprime φ A Q hQ hA hQ0 hsplit hnodup

end Langlands.Jacquet
