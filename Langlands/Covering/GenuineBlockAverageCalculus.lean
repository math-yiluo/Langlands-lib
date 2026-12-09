import Langlands.Global.RankinSelberg.DualWhittakerCore.DualCuspidal
import Langlands.Covering.AdeleBoxIntegrals
import Langlands.Covering.GenuineBorelColumnLift
import Langlands.Covering.GenuineBlockConstantTerm

/-!
# Calculus of block unipotent averages on a cover

Let `p : E →* GL_r(𝔸_K)` be a cover with a lift `s` of `GL_r(K)` and a family `U` of lifts of the
adelic unipotent radicals of the standard maximal block parabolic subgroups. This module proves
the rules for the averages `blockUnipotentAverage (U.lift h) f` along these lifted radicals that
are used to manipulate constant terms along standard block parabolic subgroups:

* an average is a box integral over adelic fundamental domains (`blockUnipotentAverage_eq_box`),
  it is continuous for continuous rationally periodic functions, left invariant under the lifted
  radical (`blockUnipotentAverage_lift_mul`), the identity on invariant functions, and a factor
  invariant under the lifted radical comes out of the average of a conjugate
  (`blockUnipotentAverage_conj_mul`);
* for a rational matrix `γ` with zero lower left block, `u(X) s(γ) = s(γ) u(A⁻¹ X D)`
  (`lift_mul_section`), so averaging preserves left invariance under `s γ`
  (`blockUnipotentAverage_section_mul`);
* the averages along the radicals of shapes `(a, b)` and `(a', b')` commute on continuous
  functions left invariant under the lifts of the rational upper triangular matrices, provided the
  lifts come from one homomorphic lift of the upper unitriangular group
  (`blockUnipotentAverage_comm`);
* for the folds `stepFold U S L` of the step averages selected by `S` (of which
  `blockConstantTerm` is an instance), the order of the averages does not matter, adding a step
  applies its average last (`stepFold_insert`), the fold is left invariant under the lifted radical
  of each selected step (`stepFold_lift_mul`) and under the lifts of rational matrices whose lower
  left blocks vanish for the selected steps (`stepFold_section_mul`).

The hypotheses on the cover are that the kernel of `p` is central and of exponent dividing some
`m > 0`. Under them a homomorphic lift through `p` of an adelic block unipotent radical is unique
when it exists (`IsUnipotentLift.unique`); single unipotent elements may have several lifts.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Set Topology Filter Langlands.GeneralLinear Langlands.Global NumberField
open Multiplicative

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E]

local instance : MeasurableSpace (Adeles K) := borel _
local instance : BorelSpace (Adeles K) := ⟨rfl⟩
local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩

section Average

variable {a b : ℕ}

/-- `ψ` is left invariant under the images under `u` of the rational matrices. -/
def IsRationallyPeriodic (u : AdelicBlockUnipotent K a b →* E) (ψ : E → ℂ) : Prop :=
  ∀ (C : Matrix (Fin a) (Fin b) K) (g : E), ψ (u (ofAdd (C.map (diagonal K))) * g) = ψ g

theorem constantTermIntegrand_matrixQuotientMap {u : AdelicBlockUnipotent K a b →* E}
    {ψ : E → ℂ} (hrat : IsRationallyPeriodic u ψ) (g : E)
    (Y : Matrix (Fin a) (Fin b) (Adeles K)) :
    constantTermIntegrand u ψ g (matrixQuotientMap Y) = ψ (u (ofAdd Y) * g) := by
  obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
    (matrixQuotientMap_matrixLift (matrixQuotientMap Y)).symm
  unfold constantTermIntegrand
  rw [hC, ofAdd_add, map_mul, mul_assoc, hrat]

/-- The average of a function invariant under the whole lifted radical is the function. -/
theorem blockUnipotentAverage_eq_self_of_invariant [CompactSpace (AdeleQuotient K)]
    (u : AdelicBlockUnipotent K a b →* E) {ψ : E → ℂ} (hψ : ∀ Y g, ψ (u Y * g) = ψ g) :
    blockUnipotentAverage u ψ = ψ := by
  funext g
  simp only [blockUnipotentAverage, constantTermIntegrand, hψ, integral_const, measureReal_def,
    matrixQuotientHaar_univ, ENNReal.toReal_one, one_smul]

/-- A factor invariant under the lifted radical comes out of the average of a conjugate. -/
theorem blockUnipotentAverage_conj_mul [CompactSpace (AdeleQuotient K)]
    (u : AdelicBlockUnipotent K a b →* E) (ψ β : E → ℂ) (hβ : ∀ Y g, β (u Y * g) = β g)
    (g : E) :
    blockUnipotentAverage u (fun e => starRingEnd ℂ (ψ e) * β e) g =
      starRingEnd ℂ (blockUnipotentAverage u ψ g) * β g := by
  simp only [blockUnipotentAverage, constantTermIntegrand, hβ]
  rw [integral_mul_const, integral_conj]

theorem boxIntegrand_periodic {u : AdelicBlockUnipotent K a b →* E} {ψ : E → ℂ}
    (hrat : IsRationallyPeriodic u ψ) (g : E) (c : Fin a × Fin b → K)
    (t : Fin a × Fin b → Adeles K) :
    ψ (u (ofAdd (Matrix.of fun i j => (t + rationalVector c) (i, j))) * g) =
      ψ (u (ofAdd (Matrix.of fun i j => t (i, j))) * g) := by
  have hmat : (Matrix.of fun i j => (t + rationalVector c) (i, j)) =
      (Matrix.of fun i j => c (i, j)).map (diagonal K) + Matrix.of fun i j => t (i, j) := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply, Matrix.map_apply]
    exact add_comm _ _
  rw [hmat, ofAdd_add, map_mul, mul_assoc, hrat]

variable [TopologicalSpace E] [ContinuousMul E]

/-- The box integrand of a continuous function. -/
theorem continuous_boxIntegrand {u : AdelicBlockUnipotent K a b →* E} (hu : Continuous u)
    {ψ : E → ℂ} (hψ : Continuous ψ) (g : E) :
    Continuous fun X : Fin a × Fin b → Adeles K =>
      ψ (u (ofAdd (Matrix.of fun i j => X (i, j))) * g) := by
  refine hψ.comp ((hu.comp (continuous_ofAdd.comp ?_)).mul continuous_const)
  exact continuous_matrix fun i j => continuous_apply (i, j)

variable [CompactSpace (AdeleQuotient K)]

/-- The average as an integral over the box of fundamental domains. -/
theorem blockUnipotentAverage_eq_box {u : AdelicBlockUnipotent K a b →* E} (hu : Continuous u)
    {ψ : E → ℂ} (hψ : Continuous ψ) (hrat : IsRationallyPeriodic u ψ) (g : E) :
    blockUnipotentAverage u ψ g =
      ∫ X : Fin a × Fin b → Adeles K, ψ (u (ofAdd (Matrix.of fun i j => X (i, j))) * g)
        ∂(Measure.pi fun _ => adeleBoxMeasure K) := by
  have hcont : Continuous (constantTermIntegrand u ψ g) := by
    rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff,
      show constantTermIntegrand u ψ g ∘ matrixQuotientMap = _ from
        funext (constantTermIntegrand_matrixQuotientMap hrat g)]
    exact hψ.comp ((hu.comp continuous_ofAdd).mul continuous_const)
  have hm := measurePreserving_matrixQuotientMap_entries K
    (isCovolumeOneAdeleHaar_adeleCovolumeHaar K) a b
  unfold blockUnipotentAverage
  rw [← hm.map_eq, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  simp only [constantTermIntegrand_matrixQuotientMap hrat]
  rfl

/-- The average of a continuous rationally periodic function is continuous. -/
theorem continuous_blockUnipotentAverage {u : AdelicBlockUnipotent K a b →* E}
    (hu : Continuous u) {ψ : E → ℂ} (hψ : Continuous ψ) (hrat : IsRationallyPeriodic u ψ) :
    Continuous (blockUnipotentAverage u ψ) := by
  have hΦ : Continuous (Function.uncurry (constantTermIntegrand u ψ)) := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_matrixQuotientMap (K := K) a b)).continuous_comp_iff]
    have hcomp : Function.uncurry (constantTermIntegrand u ψ) ∘ Prod.map id matrixQuotientMap =
        fun z : E × Matrix (Fin a) (Fin b) (Adeles K) => ψ (u (ofAdd z.2) * z.1) :=
      funext fun z => constantTermIntegrand_matrixQuotientMap hrat z.1 z.2
    rw [hcomp]
    exact hψ.comp (((hu.comp continuous_ofAdd).comp continuous_snd).mul continuous_fst)
  exact continuous_integral_of_compactSpace (matrixQuotientHaar K a b) hΦ

/-- The average is left invariant under the lifted radical. -/
theorem blockUnipotentAverage_lift_mul {u : AdelicBlockUnipotent K a b →* E} (hu : Continuous u)
    {ψ : E → ℂ} (hψ : Continuous ψ) (hrat : IsRationallyPeriodic u ψ)
    (Y : AdelicBlockUnipotent K a b) (g : E) :
    blockUnipotentAverage u ψ (u Y * g) = blockUnipotentAverage u ψ g := by
  rw [blockUnipotentAverage_eq_box hu hψ hrat, blockUnipotentAverage_eq_box hu hψ hrat]
  have h := integral_box_add (continuous_boxIntegrand hu hψ g) (boxIntegrand_periodic hrat g)
    (fun ij : Fin a × Fin b => toAdd Y ij.1 ij.2)
  rw [← h]
  congr 1
  funext X
  have hmat : (Matrix.of fun i j => (X + fun ij : Fin a × Fin b => toAdd Y ij.1 ij.2) (i, j)) =
      (Matrix.of fun i j => X (i, j)) + toAdd Y := by
    ext i j
    rfl
  rw [hmat, ofAdd_add, ofAdd_toAdd, map_mul, mul_assoc]

end Average

section BlockConjugation

variable {R : Type*} [CommRing R] {a b n : ℕ}

/-- The consecutive numbering `Fin a ⊕ Fin b ≃ Fin n` of the block coordinates. -/
abbrev blockEquiv (h : a + b = n) : Fin a ⊕ Fin b ≃ Fin n :=
  Langlands.Automorphic.blockEquiv h

/-- The upper left `a × a` diagonal block of an `n × n` matrix, for `a + b = n`. -/
def upperLeftBlock (h : a + b = n) (g : Matrix (Fin n) (Fin n) R) : Matrix (Fin a) (Fin a) R :=
  Matrix.of fun i j => g (blockEquiv h (.inl i)) (blockEquiv h (.inl j))

/-- The lower right `b × b` diagonal block of an `n × n` matrix, for `a + b = n`. -/
def lowerRightBlock (h : a + b = n) (g : Matrix (Fin n) (Fin n) R) : Matrix (Fin b) (Fin b) R :=
  Matrix.of fun i j => g (blockEquiv h (.inr i)) (blockEquiv h (.inr j))

/-- The entries of `g` in the rows from `a` on and the columns before `a` vanish. -/
def HasZeroLowerLeftBlock (a : ℕ) (g : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, a ≤ i.val → j.val < a → g i j = 0

theorem submatrix_blockEquiv_eq_fromBlocks (h : a + b = n) {g : Matrix (Fin n) (Fin n) R}
    (hg : HasZeroLowerLeftBlock a g) :
    g.submatrix (blockEquiv h) (blockEquiv h) = Matrix.fromBlocks (upperLeftBlock h g)
      (Matrix.of fun i j => g (blockEquiv h (.inl i)) (blockEquiv h (.inr j))) 0
      (lowerRightBlock h g) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · refine hg _ _ ?_ ?_
    · simp [blockEquiv]
    · simp [blockEquiv]
  · rfl

theorem isUnit_det_upperLeftBlock (h : a + b = n) (g : GeneralLinear n R)
    (hg : HasZeroLowerLeftBlock a g.val) :
    IsUnit (upperLeftBlock h g.val).det ∧ IsUnit (lowerRightBlock h g.val).det := by
  have hd : IsUnit (g.val.submatrix (blockEquiv h) (blockEquiv h)).det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact (Matrix.GeneralLinearGroup.det g).isUnit
  rw [submatrix_blockEquiv_eq_fromBlocks h hg, Matrix.det_fromBlocks_zero₂₁] at hd
  exact ⟨isUnit_of_mul_isUnit_left hd, isUnit_of_mul_isUnit_right hd⟩

/-- For `g` with zero lower left block, with diagonal blocks `A` and `D`, the block unipotent
`n(X)` satisfies `n(X) g = g n(A⁻¹ X D)`. -/
theorem blockUnipotent_mul_eq_mul_blockUnipotent (h : a + b = n) (g : GeneralLinear n R)
    (hg : HasZeroLowerLeftBlock a g.val) (Ainv : Matrix (Fin a) (Fin a) R)
    (hA : upperLeftBlock h g.val * Ainv = 1) (X : Matrix (Fin a) (Fin b) R) :
    blockUnipotent h X * g = g * blockUnipotent h (Ainv * X * lowerRightBlock h g.val) := by
  apply Units.ext
  have key : ∀ M N : Matrix (Fin n) (Fin n) R,
      M.submatrix (blockEquiv h) (blockEquiv h) = N.submatrix (blockEquiv h) (blockEquiv h) →
        M = N := by
    intro M N hMN
    ext i j
    simpa using congrFun (congrFun hMN ((blockEquiv h).symm i)) ((blockEquiv h).symm j)
  have hn (Y : Matrix (Fin a) (Fin b) R) :
      (blockUnipotent h Y : Matrix (Fin n) (Fin n) R).submatrix (blockEquiv h) (blockEquiv h) =
        Matrix.fromBlocks 1 Y 0 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, blockUnipotent_val, Matrix.reindex_apply, blockEquiv,
      Equiv.symm_apply_apply]
  apply key
  rw [Units.val_mul, Units.val_mul, ← Matrix.submatrix_mul_equiv _ _ _ (blockEquiv h),
    ← Matrix.submatrix_mul_equiv _ _ _ (blockEquiv h), hn, hn, submatrix_blockEquiv_eq_fromBlocks h hg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have hY : upperLeftBlock h g.val * (Ainv * X * lowerRightBlock h g.val) =
      X * lowerRightBlock h g.val := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    hY]
  rw [add_comm]

end BlockConjugation

section BoxMul

variable {a b : ℕ}

/-- The additive map `X ↦ M X N` of adelic `a × b` matrices, for rational matrices `M` and `N`,
in box coordinates. -/
def boxMul (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K) :
    (Fin a × Fin b → Adeles K) →+ (Fin a × Fin b → Adeles K) where
  toFun X ij :=
    (M.map (diagonal K) * Matrix.of (fun i j => X (i, j)) * N.map (diagonal K)) ij.1 ij.2
  map_zero' := by
    funext ij
    change (M.map (diagonal K) * (0 : Matrix (Fin a) (Fin b) (Adeles K)) *
      N.map (diagonal K)) ij.1 ij.2 = 0
    simp
  map_add' X Y := by
    funext ij
    change (M.map (diagonal K) * (Matrix.of (fun i j => X (i, j)) +
      Matrix.of (fun i j => Y (i, j))) * N.map (diagonal K)) ij.1 ij.2 = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl

theorem of_boxMul (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K)
    (X : Fin a × Fin b → Adeles K) :
    (Matrix.of fun i j => boxMul M N X (i, j)) =
      M.map (diagonal K) * Matrix.of (fun i j => X (i, j)) * N.map (diagonal K) := by
  ext i j
  rfl

theorem boxMul_boxMul (M M' : Matrix (Fin a) (Fin a) K) (N N' : Matrix (Fin b) (Fin b) K)
    (X : Fin a × Fin b → Adeles K) :
    boxMul M' N' (boxMul M N X) = boxMul (M' * M) (N * N') X := by
  funext ij
  change (M'.map (diagonal K) * (Matrix.of fun i j => boxMul M N X (i, j)) *
    N'.map (diagonal K)) ij.1 ij.2 = ((M' * M).map (diagonal K) * Matrix.of (fun i j => X (i, j)) *
      (N * N').map (diagonal K)) ij.1 ij.2
  rw [of_boxMul, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

theorem boxMul_one_one (X : Fin a × Fin b → Adeles K) : boxMul 1 1 X = X := by
  funext ij
  change ((1 : Matrix (Fin a) (Fin a) K).map (diagonal K) * Matrix.of (fun i j => X (i, j)) *
    (1 : Matrix (Fin b) (Fin b) K).map (diagonal K)) ij.1 ij.2 = X ij
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem continuous_boxMul (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K) :
    Continuous (boxMul M N) := by
  refine continuous_pi fun ij => ?_
  have hof : Continuous fun X : Fin a × Fin b → Adeles K => Matrix.of fun i j => X (i, j) :=
    continuous_matrix fun i j => continuous_apply (i, j)
  exact ((continuous_const.matrix_mul hof).matrix_mul continuous_const).matrix_elem ij.1 ij.2

theorem boxMul_rationalVector (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K)
    (c : Fin a × Fin b → K) :
    boxMul M N (rationalVector c) =
      rationalVector fun ij => (M * Matrix.of (fun i j => c (i, j)) * N) ij.1 ij.2 := by
  funext ij
  change (M.map (diagonal K) * (Matrix.of fun i j => c (i, j)).map (diagonal K) *
    N.map (diagonal K)) ij.1 ij.2 = diagonal K ((M * Matrix.of (fun i j => c (i, j)) * N) ij.1 ij.2)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl

/-- `X ↦ M X N` as an additive automorphism, for invertible rational `M` and `N`. -/
def boxMulEquiv (M M' : Matrix (Fin a) (Fin a) K) (N N' : Matrix (Fin b) (Fin b) K)
    (hM : M' * M = 1) (hM' : M * M' = 1) (hN : N * N' = 1) (hN' : N' * N = 1) :
    (Fin a × Fin b → Adeles K) ≃+ (Fin a × Fin b → Adeles K) :=
  AddEquiv.mk' ⟨boxMul M N, boxMul M' N', fun X => by rw [boxMul_boxMul, hM, hN, boxMul_one_one],
    fun X => by rw [boxMul_boxMul, hM', hN', boxMul_one_one]⟩ (map_add (boxMul M N))

end BoxMul

section Commutation

variable {R : Type*} [CommRing R] {a b a' b' n : ℕ}

theorem blockUnipotent_apply (h : a + b = n) (X : Matrix (Fin a) (Fin b) R) (i j : Fin n) :
    (blockUnipotent h X : Matrix (Fin n) (Fin n) R) i j =
      if hij : i.val < a ∧ a ≤ j.val then
        X ⟨i.val, hij.1⟩ ⟨j.val - a, by have := j.isLt; omega⟩
      else if i = j then 1 else 0 := by
  obtain ⟨x, rfl⟩ := (blockEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (blockEquiv h).surjective j
  rw [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [blockEquiv, Equiv.symm_apply_apply]
  rcases x with x | x <;> rcases y with y | y
  · have hy := y.isLt
    simp only [Matrix.fromBlocks_apply₁₁, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd, Matrix.one_apply]
    rw [dite_eq_right (by omega)]
    simp [Fin.ext_iff]
  · have hx := x.isLt
    simp only [Matrix.fromBlocks_apply₁₂, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    rw [dite_eq_left ⟨hx, by omega⟩]
    congr
    ext
    simp
  · have hy := y.isLt
    simp only [Matrix.fromBlocks_apply₂₁, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
      Matrix.zero_apply]
    rw [dite_eq_right (by omega), ite_eq_right]
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  · simp only [Matrix.fromBlocks_apply₂₂, Equiv.trans_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Matrix.one_apply]
    rw [dite_eq_right (by omega)]
    simp [Fin.ext_iff]

theorem blockUnipotent_isUpperTriangular (h : a + b = n) (X : Matrix (Fin a) (Fin b) R) :
    (blockUnipotent h X : Matrix (Fin n) (Fin n) R).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  rw [blockUnipotent_apply, dite_eq_right (by rw [Fin.lt_def] at hji; omega), ite_eq_right (ne_of_gt hji)]

theorem hasZeroLowerLeftBlock_of_isUpperTriangular {g : Matrix (Fin n) (Fin n) R}
    (hg : g.IsUpperTriangular) (a : ℕ) : HasZeroLowerLeftBlock a g := fun i j hi hj =>
  hg (show j < i by rw [Fin.lt_def]; omega)

/-- The product of the radical parts of the block unipotents of shapes `(a', b')` and `(a, b)`,
in this order, vanishes when `a ≤ a'`. -/
theorem blockUnipotent_sub_one_mul_sub_one (h : a + b = n) (h' : a' + b' = n) (ha : a ≤ a')
    (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin a') (Fin b') R) :
    ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) *
      ((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : a' ≤ k.val
  · have hz : ((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) k j = 0 := by
      rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega), sub_self]
    rw [hz, mul_zero]
  · have hz : ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) i k = 0 := by
      rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega), sub_self]
    rw [hz, zero_mul]

/-- The correction term in the commutation of the radicals of shapes `(a, b)` and `(a', b')`:
the block of shape `(a, b)` of the product of their radical parts. -/
def commutationCorrection (h : a + b = n) (h' : a' + b' = n) (X : Matrix (Fin a) (Fin b) R)
    (Y : Matrix (Fin a') (Fin b') R) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i j => (((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) *
    ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1)) (blockEquiv h (.inl i))
      (blockEquiv h (.inr j))

theorem blockUnipotent_commutationCorrection (h : a + b = n) (h' : a' + b' = n) (ha : a ≤ a')
    (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin a') (Fin b') R) :
    (blockUnipotent h (commutationCorrection h h' X Y) : Matrix (Fin n) (Fin n) R) - 1 =
      ((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) *
        ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) := by
  ext i j
  rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply]
  split_ifs with hij hij'
  · exact absurd hij' (fun he => by rw [he] at hij; omega)
  · rw [sub_zero]
    simp only [commutationCorrection, Matrix.of_apply]
    have hi : blockEquiv h (.inl ⟨i.val, hij.1⟩) = i := by
      ext
      simp [blockEquiv]
    have hj : blockEquiv h (.inr ⟨j.val - a, by have := j.isLt; omega⟩) = j := by
      ext
      simp [blockEquiv]
      omega
    rw [hi, hj]
  · rw [sub_self, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i.val < a
    · have hz : ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) k j = 0 := by
        rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega),
          sub_self]
      rw [hz, mul_zero]
    · have hz : ((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) i k = 0 := by
        rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega),
          sub_self]
      rw [hz, zero_mul]
  · rw [sub_self, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i.val < a
    · have hz : ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) k j = 0 := by
        rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega),
          sub_self]
      rw [hz, mul_zero]
    · have hz : ((blockUnipotent h X : Matrix (Fin n) (Fin n) R) - 1) i k = 0 := by
        rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega),
          sub_self]
      rw [hz, zero_mul]

private theorem one_add_mul_one_add_eq {M : Type*} [Ring M] (D₁ D₂ D : M) (h₂₁ : D₂ * D₁ = 0)
    (h₁ : D₁ * D = 0) (hD : D = D₁ * D₂) :
    (1 + D₁) * (1 + D₂) = (1 + D₂) * ((1 + D₁) * (1 + D)) := by
  have h1 : (1 + D₁) * (1 + D) = 1 + D₁ + D := by
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, h₁, add_zero]
  rw [h1, hD]
  have h3 : D₂ * (D₁ * D₂) = 0 := by rw [← mul_assoc, h₂₁, zero_mul]
  simp only [mul_add, add_mul, one_mul, mul_one, h₂₁, h3, add_zero]
  abel

/-- Commutation of the block unipotents of shapes `(a, b)` and `(a', b')` with `a ≤ a'`:
`n(X) n'(Y) = n'(Y) n(X + W)` for the correction `W = commutationCorrection h h' X Y`. -/
theorem blockUnipotent_mul_blockUnipotent (h : a + b = n) (h' : a' + b' = n) (ha : a ≤ a')
    (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin a') (Fin b') R) :
    blockUnipotent h X * blockUnipotent h' Y =
      blockUnipotent h' Y * blockUnipotent h (X + commutationCorrection h h' X Y) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, blockUnipotent_add, Units.val_mul]
  have e1 := (add_sub_cancel (1 : Matrix (Fin n) (Fin n) R)
    (blockUnipotent h X : Matrix (Fin n) (Fin n) R)).symm
  have e2 := (add_sub_cancel (1 : Matrix (Fin n) (Fin n) R)
    (blockUnipotent h' Y : Matrix (Fin n) (Fin n) R)).symm
  have e3 := (add_sub_cancel (1 : Matrix (Fin n) (Fin n) R)
    (blockUnipotent h (commutationCorrection h h' X Y) : Matrix (Fin n) (Fin n) R)).symm
  rw [e1, e2, e3]
  exact one_add_mul_one_add_eq _ _ _ (blockUnipotent_sub_one_mul_sub_one h h' ha X Y)
    (blockUnipotent_sub_one_mul_sub_one h h le_rfl _ X)
    (blockUnipotent_commutationCorrection h h' ha X Y)

/-- The correction term vanishes outside the columns `j` with `a' ≤ a + j`. -/
theorem commutationCorrection_eq_zero (h : a + b = n) (h' : a' + b' = n)
    (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin a') (Fin b') R) (i : Fin a) (j : Fin b)
    (hj : ¬ a' ≤ a + j.val) : commutationCorrection h h' X Y i j = 0 := by
  simp only [commutationCorrection, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz : ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) k (blockEquiv h (.inr j)) =
      0 := by
    rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right, sub_self]
    simp [blockEquiv]
    omega
  rw [hz, mul_zero]

/-- The correction term depends only on the entries of `X` in the columns `k` with
`a + k < a'`. -/
theorem commutationCorrection_congr (h : a + b = n) (h' : a' + b' = n)
    {X X' : Matrix (Fin a) (Fin b) R} (Y : Matrix (Fin a') (Fin b') R)
    (hXX' : ∀ i k, a + k.val < a' → X i k = X' i k) :
    commutationCorrection h h' X Y = commutationCorrection h h' X' Y := by
  ext i j
  simp only [commutationCorrection, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < a'
  · congr 1
    rw [Matrix.sub_apply, Matrix.sub_apply, blockUnipotent_apply, blockUnipotent_apply]
    split_ifs with hik
    · rw [hXX' _ _ (by simp only; omega)]
    all_goals rfl
  · have hz : ((blockUnipotent h' Y : Matrix (Fin n) (Fin n) R) - 1) k (blockEquiv h (.inr j)) =
        0 := by
      rw [Matrix.sub_apply, blockUnipotent_apply, Matrix.one_apply, dite_eq_right (by omega),
        sub_self]
    rw [hz, mul_zero, mul_zero]

theorem commutationCorrection_zero (h : a + b = n) (h' : a' + b' = n)
    (Y : Matrix (Fin a') (Fin b') R) : commutationCorrection h h' 0 Y = 0 := by
  ext i j
  simp [commutationCorrection]

end Commutation

section Conjugation

variable [TopologicalSpace E] {r : ℕ} {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  {a b : ℕ}

theorem upperLeftBlock_rational (h : a + b = r) (γ : RationalGL K r) :
    upperLeftBlock h (AdelicGL.rational K r γ).val = (upperLeftBlock h γ.val).map (diagonal K) :=
  rfl

theorem lowerRightBlock_rational (h : a + b = r) (γ : RationalGL K r) :
    lowerRightBlock h (AdelicGL.rational K r γ).val =
      (lowerRightBlock h γ.val).map (diagonal K) :=
  rfl

/-- Conjugating the lifted radical by the lift of a rational matrix with zero lower left block:
`u(X) s(γ) = s(γ) u(A⁻¹ X D)` for the diagonal blocks `A`, `D` of `γ`. The maps `X ↦ u(X)` and
`X ↦ s(γ) u(A⁻¹ X D) s(γ)⁻¹` are homomorphic lifts of the same radical through `p`;
`IsUnipotentLift.unique` identifies them when the kernel of `p` is central of finite exponent, and
right multiplication by `s(γ)` gives the equality. -/
theorem lift_mul_section (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (h : a + b = r) (γ : RationalGL K r)
    (hγ : HasZeroLowerLeftBlock a γ.val) (Ainv : Matrix (Fin a) (Fin a) K)
    (hA : upperLeftBlock h γ.val * Ainv = 1) (X : Matrix (Fin a) (Fin b) (Adeles K)) :
    U.lift h (ofAdd X) * s γ = s γ * U.lift h (ofAdd (Ainv.map (diagonal K) * X *
      (lowerRightBlock h γ.val).map (diagonal K))) := by
  set M := Ainv.map (diagonal K)
  set N := (lowerRightBlock h γ.val).map (diagonal K)
  let u₂ : AdelicBlockUnipotent K a b →* E :=
    { toFun := fun Y => s γ * U.lift h (ofAdd (M * toAdd Y * N)) * (s γ)⁻¹
      map_one' := by simp
      map_mul' := fun Y Z => by
        simp only [toAdd_mul, Matrix.mul_add, Matrix.add_mul, ofAdd_add, map_mul]
        group }
  have hγ' : HasZeroLowerLeftBlock a (AdelicGL.rational K r γ).val := fun i j hi hj => by
    rw [AdelicGL.rational_apply, hγ i j hi hj, map_zero]
  have hA' : upperLeftBlock h (AdelicGL.rational K r γ).val * M = 1 := by
    rw [upperLeftBlock_rational, ← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu₂ : IsUnipotentLift p h u₂ := by
    intro Y
    change p (s γ * U.lift h (ofAdd (M * toAdd (ofAdd Y) * N)) * (s γ)⁻¹) = _
    rw [map_mul, map_mul, map_inv, U.map_rational, toAdd_ofAdd, U.isUnipotentLift h,
      mul_inv_eq_iff_eq_mul, blockUnipotent_mul_eq_mul_blockUnipotent h _ hγ' M hA',
      lowerRightBlock_rational]
  have heq := DFunLike.congr_fun (IsUnipotentLift.unique hcent hm hker (U.isUnipotentLift h) hu₂)
    (ofAdd X)
  change U.lift h (ofAdd X) = s γ * U.lift h (ofAdd (M * toAdd (ofAdd X) * N)) * (s γ)⁻¹ at heq
  rw [heq, toAdd_ofAdd, inv_mul_cancel_right]

variable [ContinuousMul E] [CompactSpace (AdeleQuotient K)]

/-- The average along the radical of shape `(a, b)` of a function invariant under the lift of a
rational matrix with zero lower left block is again invariant under it. -/
theorem blockUnipotentAverage_section_mul (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (h : a + b = r) (γ : RationalGL K r)
    (hγ : HasZeroLowerLeftBlock a γ.val) {ψ : E → ℂ} (hψ : Continuous ψ)
    (hrat : IsRationallyPeriodic (U.lift h) ψ) (hψγ : ∀ g, ψ (s γ * g) = ψ g) (g : E) :
    blockUnipotentAverage (U.lift h) ψ (s γ * g) = blockUnipotentAverage (U.lift h) ψ g := by
  obtain ⟨hAu, hDu⟩ := isUnit_det_upperLeftBlock h γ hγ
  set A := upperLeftBlock h γ.val
  set D := lowerRightBlock h γ.val
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  have hA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAu
  have hD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDu
  have hD' : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  rw [blockUnipotentAverage_eq_box (U.continuous_lift h) hψ hrat,
    blockUnipotentAverage_eq_box (U.continuous_lift h) hψ hrat]
  have hbox := integral_box_comp_addEquiv (boxMulEquiv A⁻¹ A D D⁻¹ hA hA' hD hD')
    (continuous_boxMul _ _) (continuous_boxMul _ _)
    (fun c => ⟨_, boxMul_rationalVector _ _ c⟩) (fun c => ⟨_, boxMul_rationalVector _ _ c⟩)
    (continuous_boxIntegrand (U.continuous_lift h) hψ g) (boxIntegrand_periodic hrat g)
  rw [← hbox]
  congr 1
  funext X
  rw [← mul_assoc, lift_mul_section U hcent hm hker h γ hγ A⁻¹ hA, mul_assoc, hψγ]
  change _ = ψ (U.lift h (ofAdd (Matrix.of fun i j => boxMul A⁻¹ D X (i, j))) * g)
  rw [of_boxMul]

end Conjugation

section CoverCommutation

variable [TopologicalSpace E] {r : ℕ} {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  {a b a' b' : ℕ}

/-- `f` is left invariant under the lifts of the rational upper triangular matrices. -/
def IsBorelInvariant (s : RationalGL K r →* E) (f : E → ℂ) : Prop :=
  ∀ γ : RationalGL K r, γ.val.IsUpperTriangular → ∀ g, f (s γ * g) = f g

theorem IsBorelInvariant.isRationallyPeriodic (U : UnipotentLiftFamily p s) {f : E → ℂ}
    (hf : IsBorelInvariant s f) (h : a + b = r) : IsRationallyPeriodic (U.lift h) f :=
  fun C g => by rw [U.lift_rational]; exact hf _ (blockUnipotent_isUpperTriangular h C) g

/-- The commutation of the lifted radicals of shapes `(a, b)` and `(a', b')`, `a ≤ a'`, through a
compatible homomorphic lift of the upper unitriangular group. -/
theorem lift_mul_lift (U : UnipotentLiftFamily p s) {ℓ : upperUnipotent r (Adeles K) →* E}
    (hl : IsCompatibleBorelLift U ℓ) (h : a + b = r) (h' : a' + b' = r) (ha : a ≤ a')
    (X : Matrix (Fin a) (Fin b) (Adeles K)) (Y : Matrix (Fin a') (Fin b') (Adeles K)) :
    U.lift h (ofAdd X) * U.lift h' (ofAdd Y) =
      U.lift h' (ofAdd Y) * U.lift h (ofAdd (X + commutationCorrection h h' X Y)) := by
  rw [← hl h, ← hl h', ← hl h, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, toAdd_ofAdd]
  exact blockUnipotent_mul_blockUnipotent h h' ha X Y

variable [ContinuousMul E] [CompactSpace (AdeleQuotient K)]

/-- The averages along the lifted radicals of shapes `(a, b)` and `(a', b')` commute on
continuous functions invariant under the lifts of the rational upper triangular matrices. -/
theorem blockUnipotentAverage_comm (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) {ℓ : upperUnipotent r (Adeles K) →* E}
    (hl : IsCompatibleBorelLift U ℓ) (h : a + b = r) (h' : a' + b' = r) (ha : a ≤ a')
    {f : E → ℂ} (hf : Continuous f) (hfB : IsBorelInvariant s f) :
    blockUnipotentAverage (U.lift h') (blockUnipotentAverage (U.lift h) f) =
      blockUnipotentAverage (U.lift h) (blockUnipotentAverage (U.lift h') f) := by
  funext e
  have hu := U.continuous_lift h
  have hu' := U.continuous_lift h'
  have hf_u := hfB.isRationallyPeriodic U h
  have hf_u' := hfB.isRationallyPeriodic U h'
  have hAf_u' : IsRationallyPeriodic (U.lift h') (blockUnipotentAverage (U.lift h) f) :=
    fun C g => by
      rw [U.lift_rational]
      exact blockUnipotentAverage_section_mul U hcent hm hker h _
        (hasZeroLowerLeftBlock_of_isUpperTriangular (blockUnipotent_isUpperTriangular h' C) a)
        hf hf_u (hfB _ (blockUnipotent_isUpperTriangular h' C)) g
  have hA'f_u : IsRationallyPeriodic (U.lift h) (blockUnipotentAverage (U.lift h') f) :=
    fun C g => by
      rw [U.lift_rational]
      exact blockUnipotentAverage_section_mul U hcent hm hker h' _
        (hasZeroLowerLeftBlock_of_isUpperTriangular (blockUnipotent_isUpperTriangular h C) a')
        hf hf_u' (hfB _ (blockUnipotent_isUpperTriangular h C)) g
  rw [blockUnipotentAverage_eq_box hu' (continuous_blockUnipotentAverage hu hf hf_u) hAf_u',
    blockUnipotentAverage_eq_box hu (continuous_blockUnipotentAverage hu' hf hf_u') hA'f_u]
  simp only [blockUnipotentAverage_eq_box hu hf hf_u, blockUnipotentAverage_eq_box hu' hf hf_u']
  have hof : ∀ {c d : ℕ}, Continuous fun X : Fin c × Fin d → Adeles K =>
      Matrix.of fun i j => X (i, j) := continuous_matrix fun i j => continuous_apply (i, j)
  -- the shear in the inner integral
  have hinner : ∀ Y : Fin a' × Fin b' → Adeles K,
      ∫ X : Fin a × Fin b → Adeles K, f (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) *
        (U.lift h' (ofAdd (Matrix.of fun i j => Y (i, j))) * e))
          ∂(Measure.pi fun _ => adeleBoxMeasure K) =
      ∫ X : Fin a × Fin b → Adeles K, f (U.lift h' (ofAdd (Matrix.of fun i j => Y (i, j))) *
        (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) * e))
          ∂(Measure.pi fun _ => adeleBoxMeasure K) := by
    intro Y
    set Yt : Matrix (Fin a') (Fin b') (Adeles K) := Matrix.of fun i j => Y (i, j)
    let G : (Fin a × Fin b → Adeles K) → ℂ := fun X =>
      f (U.lift h' (ofAdd Yt) * (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) * e))
    let W : (Fin a × Fin b → Adeles K) → Fin a × Fin b → Adeles K := fun X ij =>
      commutationCorrection h h' (Matrix.of fun i j => X (i, j)) Yt ij.1 ij.2
    have hG : Continuous G :=
      hf.comp (continuous_const.mul ((hu.comp (continuous_ofAdd.comp hof)).mul continuous_const))
    have hW : Continuous W := by
      refine continuous_pi fun ij => ?_
      have hN : Continuous fun X : Fin a × Fin b → Adeles K =>
          (blockUnipotent h (Matrix.of fun i j => X (i, j)) : Matrix (Fin r) (Fin r) (Adeles K)) :=
        Units.continuous_val.comp ((continuous_blockUnipotent h).comp hof)
      exact ((hN.sub continuous_const).matrix_mul continuous_const).matrix_elem _ _
    have hWP : ∀ t ij, ¬ (a' ≤ a + ij.2.val) → W t ij = 0 := fun t ij hij =>
      commutationCorrection_eq_zero h h' _ Yt ij.1 ij.2 hij
    have hWdep : ∀ t t', (∀ ij, ¬ (a' ≤ a + (ij : Fin a × Fin b).2.val) → t ij = t' ij) →
        W t = W t' := by
      intro t t' htt'
      have := commutationCorrection_congr h h' (X := Matrix.of fun i j => t (i, j))
        (X' := Matrix.of fun i j => t' (i, j)) Yt (fun i k hk => htt' (i, k) (by simp only; omega))
      funext ij
      simp only [W, this]
    have hper : ∀ c : Fin a × Fin b → K, (∀ ij, ¬ (a' ≤ a + ij.2.val) → c ij = 0) →
        ∀ t, G (t + rationalVector c) = G t := by
      intro c hc t
      set C : Matrix (Fin a) (Fin b) K := Matrix.of fun i j => c (i, j)
      have hmat : (Matrix.of fun i j => (t + rationalVector c) (i, j)) =
          C.map (diagonal K) + Matrix.of fun i j => t (i, j) := by
        ext i j
        simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply, Matrix.map_apply, C]
        exact add_comm _ _
      have hcomm : U.lift h' (ofAdd Yt) * U.lift h (ofAdd (C.map (diagonal K))) =
          U.lift h (ofAdd (C.map (diagonal K))) * U.lift h' (ofAdd Yt) := by
        rw [lift_mul_lift U hl h h' ha]
        have hz : commutationCorrection h h' (C.map (diagonal K)) Yt = 0 := by
          rw [commutationCorrection_congr h h' (X' := 0) Yt, commutationCorrection_zero]
          intro i k hk
          simp only [C, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
          rw [hc (i, k) (by simp only; omega), map_zero]
        rw [hz, add_zero]
      change f (U.lift h' (ofAdd Yt) * (U.lift h (ofAdd (Matrix.of fun i j =>
        (t + rationalVector c) (i, j))) * e)) = G t
      rw [hmat, ofAdd_add, map_mul, ← mul_assoc, ← mul_assoc, hcomm, mul_assoc, mul_assoc, hf_u]
    have hshear := integral_box_shear (fun ij : Fin a × Fin b => a' ≤ a + ij.2.val) hG hper hW
      hWP hWdep
    rw [← hshear]
    congr 1
    funext X
    change f (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) * (U.lift h' (ofAdd Yt) * e)) =
      f (U.lift h' (ofAdd Yt) * (U.lift h (ofAdd (Matrix.of fun i j => (X + W X) (i, j))) * e))
    have hXW : (Matrix.of fun i j => (X + W X) (i, j)) = Matrix.of (fun i j => X (i, j)) +
        commutationCorrection h h' (Matrix.of fun i j => X (i, j)) Yt := by
      ext i j
      rfl
    rw [← mul_assoc, lift_mul_lift U hl h h' ha, hXW, mul_assoc]
  simp only [hinner]
  refine integral_integral_swap ?_
  refine integrable_box_prod_of_continuous ?_
  exact hf.comp (((hu'.comp (continuous_ofAdd.comp (hof.comp continuous_fst)))).mul
    ((hu.comp (continuous_ofAdd.comp (hof.comp continuous_snd))).mul continuous_const))

end CoverCommutation

section Fold

variable [TopologicalSpace E] [ContinuousMul E] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- The average of the step `k`, along the lifted radical of the block shape `(r - k, k)`. -/
abbrev stepAverage (k : Fin r) : (E → ℂ) → E → ℂ :=
  blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le))

/-- The averages of the steps `k` in the list `L` that satisfy `S`, applied in the order of `L`. -/
def stepFold (S : Fin r → Prop) [DecidablePred S] (L : List (Fin r)) (φ : E → ℂ) : E → ℂ :=
  L.foldl (fun Φ (k : Fin r) => if S k then stepAverage U k Φ else Φ) φ

omit [ContinuousMul E] in
theorem stepFold_nil (S : Fin r → Prop) [DecidablePred S] (φ : E → ℂ) :
    stepFold U S [] φ = φ :=
  rfl

omit [ContinuousMul E] in
theorem stepFold_cons (S : Fin r → Prop) [DecidablePred S] (k : Fin r) (L : List (Fin r))
    (φ : E → ℂ) :
    stepFold U S (k :: L) φ = stepFold U S L (if S k then stepAverage U k φ else φ) :=
  rfl

omit [ContinuousMul E] in
theorem blockConstantTerm_eq_stepFold (B : BlockShape r) (φ : E → ℂ) :
    blockConstantTerm U B φ = stepFold U (fun k : Fin r => IsCutStep B k) (List.finRange r) φ :=
  rfl

/-- Continuous functions left invariant under the lifts of the rational upper triangular
matrices. -/
def IsBorelGood (s : RationalGL K r →* E) (f : E → ℂ) : Prop :=
  Continuous f ∧ IsBorelInvariant s f

variable (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
  (hker : ∀ x, p x = 1 → x ^ m = 1)

include hcent hm hker in
theorem IsBorelGood.stepAverage {f : E → ℂ} (hf : IsBorelGood s f) (k : Fin r) :
    IsBorelGood s (stepAverage U k f) :=
  ⟨continuous_blockUnipotentAverage (U.continuous_lift _) hf.1 (hf.2.isRationallyPeriodic U _),
    fun γ hγ g => blockUnipotentAverage_section_mul U hcent hm hker _ γ
      (hasZeroLowerLeftBlock_of_isUpperTriangular hγ _) hf.1 (hf.2.isRationallyPeriodic U _)
      (hf.2 γ hγ) g⟩

include hcent hm hker in
theorem IsBorelGood.stepFold {f : E → ℂ} (hf : IsBorelGood s f) (S : Fin r → Prop)
    [DecidablePred S] (L : List (Fin r)) : IsBorelGood s (stepFold U S L f) := by
  induction L generalizing f with
  | nil => exact hf
  | cons k L ih =>
    rw [stepFold_cons]
    split_ifs
    · exact ih (hf.stepAverage U hcent hm hker k)
    · exact ih hf

variable {ℓ : upperUnipotent r (Adeles K) →* E} (hl : IsCompatibleBorelLift U ℓ)

include hcent hm hker hl in
theorem stepAverage_comm {f : E → ℂ} (hf : IsBorelGood s f) (k k' : Fin r) :
    stepAverage U k (stepAverage U k' f) = stepAverage U k' (stepAverage U k f) := by
  by_cases hkk : r - (k : ℕ) ≤ r - (k' : ℕ)
  · exact (blockUnipotentAverage_comm U hcent hm hker hl _ _ hkk hf.1 hf.2).symm
  · exact blockUnipotentAverage_comm U hcent hm hker hl _ _ (by omega) hf.1 hf.2

include hcent hm hker hl in
theorem stepFold_stepAverage {f : E → ℂ} (hf : IsBorelGood s f) (b : Fin r) (S : Fin r → Prop)
    [DecidablePred S] (L : List (Fin r)) :
    stepFold U S L (stepAverage U b f) = stepAverage U b (stepFold U S L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons k L ih =>
    rw [stepFold_cons, stepFold_cons]
    split_ifs
    · rw [stepAverage_comm U hcent hm hker hl hf k b]
      exact ih (hf.stepAverage U hcent hm hker k)
    · exact ih hf

include hcent hm hker hl in
/-- Adding the step `b` to the selected steps applies its average after the others. -/
theorem stepFold_insert {f : E → ℂ} (hf : IsBorelGood s f) (b : Fin r) (S : Fin r → Prop)
    [DecidablePred S] (hb : ¬ S b) (S' : Fin r → Prop) [DecidablePred S']
    (hS' : ∀ k, S' k ↔ S k ∨ k = b) (L : List (Fin r)) (hL : L.Nodup) :
    stepFold U S' L f = if b ∈ L then stepAverage U b (stepFold U S L f) else stepFold U S L f := by
  induction L generalizing f with
  | nil => simp [stepFold_nil]
  | cons k L ih =>
    obtain ⟨hkL, hL'⟩ := List.nodup_cons.mp hL
    rw [stepFold_cons, stepFold_cons]
    by_cases hkb : k = b
    · subst hkb
      rw [ite_eq_left ((hS' k).mpr (Or.inr rfl)), ite_eq_right hb, ih (hf.stepAverage U hcent hm hker k) hL',
        ite_eq_right hkL, ite_eq_left List.mem_cons_self, stepFold_stepAverage U hcent hm hker hl hf]
    · have hg : IsBorelGood s (if S k then stepAverage U k f else f) := by
        split_ifs
        · exact hf.stepAverage U hcent hm hker k
        · exact hf
      have hstep : (if S' k then stepAverage U k f else f) =
          if S k then stepAverage U k f else f := by
        by_cases hk : S k
        · rw [ite_eq_left ((hS' k).mpr (Or.inl hk)), ite_eq_left hk]
        · rw [ite_eq_right (fun h => ((hS' k).mp h).elim hk hkb), ite_eq_right hk]
      rw [hstep, ih hg hL']
      by_cases hbL : b ∈ L
      · rw [ite_eq_left hbL, ite_eq_left (List.mem_cons_of_mem _ hbL)]
      · rw [ite_eq_right hbL, ite_eq_right (fun h => (List.mem_cons.mp h).elim (fun h' => hkb h'.symm) hbL)]

include hcent hm hker hl in
/-- The fold over all steps is left invariant under the lifted radical of each selected step. -/
theorem stepFold_lift_mul {f : E → ℂ} (hf : IsBorelGood s f) (S : Fin r → Prop) [DecidablePred S]
    (b : Fin r) (hb : S b) (Y : AdelicBlockUnipotent K (r - b) b) (g : E) :
    stepFold U S (List.finRange r) f (U.lift (Nat.sub_add_cancel b.isLt.le) Y * g) =
      stepFold U S (List.finRange r) f g := by
  classical
  have hins := stepFold_insert U hcent hm hker hl hf b (fun k => S k ∧ k ≠ b) (fun h => h.2 rfl) S
    (fun k => by by_cases hk : k = b <;> simp [hk, hb]) (List.finRange r) (List.nodup_finRange r)
  rw [ite_eq_left (List.mem_finRange b)] at hins
  rw [hins]
  have hg := (hf.stepFold U hcent hm hker (fun k => S k ∧ k ≠ b) (List.finRange r))
  exact blockUnipotentAverage_lift_mul (U.continuous_lift _) hg.1 (hg.2.isRationallyPeriodic U _)
    Y g

include hcent hm hker in
/-- The fold is left invariant under the lift of a rational matrix whose lower left blocks for the
selected steps vanish. -/
theorem stepFold_section_mul {f : E → ℂ} (hf : IsBorelGood s f) (S : Fin r → Prop)
    [DecidablePred S] (γ : RationalGL K r)
    (hγ : ∀ k : Fin r, S k → HasZeroLowerLeftBlock (r - k) γ.val)
    (hfγ : ∀ g, f (s γ * g) = f g) (L : List (Fin r)) (g : E) :
    stepFold U S L f (s γ * g) = stepFold U S L f g := by
  induction L generalizing f with
  | nil => exact hfγ g
  | cons k L ih =>
    rw [stepFold_cons]
    split_ifs with hk
    · refine ih (hf.stepAverage U hcent hm hker k) (fun g => ?_)
      exact blockUnipotentAverage_section_mul U hcent hm hker _ γ (hγ k hk) hf.1
        (hf.2.isRationallyPeriodic U _) hfγ g
    · exact ih hf hfγ

omit [ContinuousMul E] in
theorem stepFold_congr (S S' : Fin r → Prop) [DecidablePred S] [DecidablePred S']
    (hSS' : ∀ k, S k ↔ S' k) (L : List (Fin r)) (f : E → ℂ) :
    stepFold U S L f = stepFold U S' L f := by
  induction L generalizing f with
  | nil => rfl
  | cons k L ih =>
    rw [stepFold_cons, stepFold_cons, ih]
    by_cases hk : S k
    · rw [ite_eq_left hk, ite_eq_left ((hSS' k).mp hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk ((hSS' k).mpr h))]

end Fold

end Langlands.Covering.GenuineAutomorphic
