import Langlands.Covering.KazhdanPatterson.KPTraceSpinRestriction
import Langlands.Covering.KazhdanPatterson.KPTracePairBlock

/-! # Spin restriction to the last two coordinates of a real Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.BlockShape KPArchRadial
open scoped Classical Matrix.Norms.Operator

local notation:max "M" k:max => Matrix (Fin k) (Fin k) ℝ
local notation:max "S" k:max => (RealCliffordSpin k)

private def tailMatrix : (k : ℕ) → M 2 → M (k+2)
  | 0 => id
  | k+1 => fun a => realBlock (tailMatrix k a)

private def tailSpin : (k : ℕ) → S 2 →* S (k+2)
  | 0 => MonoidHom.id _
  | k+1 => realSpinBlock.comp (tailSpin k)

private theorem tailSpin_val (k : ℕ) (s : S 2) :
    (realSpinLinear (k+2) (tailSpin k s)).val = tailMatrix k (realSpinLinear 2 s).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (realCliffordSpinProjection _ (realSpinBlock (tailSpin k s))).val =
      realBlock (tailMatrix k _)
    rw [realSpinBlock_proj, ← ih, realSpinLinear_val]

private theorem tailSpin_scalar (k : ℕ) (a : rootsOfUnity 2 ℝ) :
    tailSpin k (realCliffordSpinScalar 2 a) = realCliffordSpinScalar (k+2) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change realSpinBlock (tailSpin k (realCliffordSpinScalar 2 a)) = _
    rw [ih, realSpinBlock_scalar]

private theorem tailSpin_continuous (k : ℕ) : Continuous (tailSpin k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact continuous_realSpinBlock.comp ih

private theorem tailSpin_restrict (k : ℕ) {H : S (k+2) → ℂ} (h : IsSpinCoefficient H) :
    IsSpinCoefficient (H ∘ tailSpin k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.realSpinBlock

private theorem tailMatrix_det (k : ℕ) (T : M 2) : (tailMatrix k T).det = T.det := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tailMatrix, det_realBlock, ih]

private theorem tailMatrix_orthogonal (k : ℕ) {T : M 2} (ht : Matrix.transpose T * T = 1) :
    Matrix.transpose (tailMatrix k T) * tailMatrix k T = 1 := by
  induction k with
  | zero => exact ht
  | succ k ih => exact realBlock_orthogonal ih

private theorem tailMatrix_first (k : ℕ) (T : M 2) (i j : Fin k) :
    tailMatrix k T (Fin.castAdd 2 i) (Fin.castAdd 2 j) = (1 : M k) i j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · change realExtendRow 1 0 (tailMatrix k T) 0 (Fin.castAdd 2 _).succ = _
      simp [Ne.symm (Fin.succ_ne_zero _)]
    · change realExtendRow 1 0 (tailMatrix k T) (Fin.castAdd 2 _).succ 0 = _
      simp
    · change realExtendRow 1 0 (tailMatrix k T) (Fin.castAdd 2 _).succ
        (Fin.castAdd 2 _).succ = _
      rw [realExtendRow_succ_succ, ih]
      simp [Matrix.one_apply]

private theorem tailIndex (k : ℕ) (j : Fin 2) :
    Fin.natAdd (k+1) j = (Fin.natAdd k j).succ := by
  apply Fin.ext
  simp [Nat.succ_add]

private theorem tailMatrix_cross (k : ℕ) (T : M 2) (i : Fin k) (j : Fin 2) :
    tailMatrix k T (Fin.castAdd 2 i) (Fin.natAdd k j) = 0 ∧
    tailMatrix k T (Fin.natAdd k j) (Fin.castAdd 2 i) = 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [tailIndex]
    cases i using Fin.cases with
    | zero =>
      change realExtendRow 1 0 (tailMatrix k T) 0 _ = 0 ∧
        realExtendRow 1 0 (tailMatrix k T) _ 0 = 0
      simp
    | succ i =>
      change realExtendRow 1 0 (tailMatrix k T) (Fin.castAdd 2 i).succ _ = 0 ∧
        realExtendRow 1 0 (tailMatrix k T) _ (Fin.castAdd 2 i).succ = 0
      simp only [realExtendRow_succ_succ]
      exact ih i

private theorem tailMatrix_last (k : ℕ) (T : M 2) (i j : Fin 2) :
    tailMatrix k T (Fin.natAdd k i) (Fin.natAdd k j) = T i j := by
  induction k with
  | zero => simp [tailMatrix]
  | succ k ih =>
    rw [tailIndex, tailIndex k j]
    change realExtendRow 1 0 (tailMatrix k T) _ _ = _
    rw [realExtendRow_succ_succ, ih]

variable {k : ℕ} [NeZero k]
local notation "B" => realPairShape k
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ

theorem realPair_index_zero (i : Fin k) :
    (B).index (0 : Fin 2) i = Fin.castAdd 2 i := by
  apply Fin.ext
  simp only [index, indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [realPairShape]

theorem realPair_index_one (j : Fin 2) :
    (B).index (1 : Fin 2) j = Fin.natAdd k j := by
  apply Fin.ext
  simp only [index, indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [realPairShape]

private theorem realPairBlock_tail (v : V) :
    (realPairBlock (1 : Y) v).val = tailMatrix k v.val := by
  ext i j
  obtain ⟨⟨a,x⟩,rfl⟩ := (B).indexEquiv.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := (B).indexEquiv.surjective j
  change (B).leviEmbedding ℝ (realPairLevi k (1,v)) ((B).index a x) ((B).index b y) =
    tailMatrix k v.val ((B).index a x) ((B).index b y)
  have cases₂ : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl
  · erw [leviEmbedding_apply_same, realPair_index_zero, realPair_index_zero, tailMatrix_first]
    rfl
  · erw [leviEmbedding_apply_ne _ _ _ _ _ (show (0 : Fin 2) ≠ 1 by decide),
      realPair_index_zero, realPair_index_one]
    exact (tailMatrix_cross k v.val x y).1.symm
  · erw [leviEmbedding_apply_ne _ _ _ _ _ (show (1 : Fin 2) ≠ 0 by decide),
      realPair_index_one, realPair_index_zero]
    exact (tailMatrix_cross k v.val y x).2.symm
  · erw [leviEmbedding_apply_same, realPair_index_one, realPair_index_one, tailMatrix_last]
    rfl

theorem det_realPairBlock_right (v : V) : (realPairBlock (1 : Y) v).val.det = v.val.det := by
  rw [realPairBlock_tail, tailMatrix_det]

theorem orthogonal_realPairBlock_right {v : V} (hv : Matrix.transpose v.val * v.val = 1) :
    Matrix.transpose (realPairBlock (1 : Y) v).val * (realPairBlock (1 : Y) v).val = 1 := by
  rw [realPairBlock_tail]
  exact tailMatrix_orthogonal k hv

/-- The action on the last two coordinates lifts along the even Clifford inclusions. -/
def realPairRestriction (k : ℕ) [NeZero k] : RealSpinRestriction 2 (k+2) where
  i := {
    toFun := realPairBlock (1 : GeneralLinear k ℝ)
    map_one' := realPairBlock_one
    map_mul' := fun v w => by rw [← realPairBlock_mul, one_mul] }
  continuous_i := continuous_realPairBlock.comp (continuous_const.prodMk continuous_id)
  j := tailSpin k
  continuous_j := tailSpin_continuous k
  project := fun s => Units.ext ((tailSpin_val k s).trans (realPairBlock_tail _).symm)
  scalar := tailSpin_scalar k
  restrict := fun {_} h => tailSpin_restrict k h

theorem realPairRestriction_apply (v : V) :
    (realPairRestriction k).i v = realPairBlock (1 : Y) v := rfl

end Langlands.KazhdanPatterson
