import Langlands.Covering.KazhdanPatterson.KPTraceSpinRow
import Langlands.Group.GL.UpperUnipotentEntryCoordinates

/-! # Normalized spin lift on triangular real matrices -/

noncomputable section
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix MeasureTheory Finset GeneralLinear
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation:max "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation:max "V" n:max => (Fin n → ℝ)
local notation:max "C₀" n:max => (UpperEntryPair n → ℝ)
local notation:max "πₛ" n:max => (realCliffordSpinProjection n)

/-- The entries above a fixed real diagonal, listed without scaling. -/
def realTriangularMatrix (a : V k) (z : C₀ k) : M k :=
  .of fun i j => if h : i < j then z ⟨(i,j), h⟩ else if i = j then a i else 0

@[simp] theorem realTriangularMatrix_diag (a : V k) (z : C₀ k) (i : Fin k) :
    realTriangularMatrix a z i i = a i := by simp [realTriangularMatrix]

@[simp] theorem realTriangularMatrix_upper (a : V k) (z : C₀ k) {i j : Fin k} (h : i < j) :
    realTriangularMatrix a z i j = z ⟨(i,j), h⟩ := by simp [realTriangularMatrix, h]

@[simp] theorem realTriangularMatrix_lower (a : V k) (z : C₀ k) {i j : Fin k} (h : j < i) :
    realTriangularMatrix a z i j = 0 := by simp [realTriangularMatrix, h.not_gt, h.ne']

@[simp] theorem realTriangularMatrix_zero (a : V k) : realTriangularMatrix a 0 = diagonal a := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [realTriangularMatrix, h]

theorem continuous_realTriangularMatrix :
    Continuous (fun p : V k × C₀ k => realTriangularMatrix p.1 p.2) := by
  apply continuous_matrix
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [realTriangularMatrix_upper _ _ h]; fun_prop
  · simp only [realTriangularMatrix_diag]; fun_prop
  · simp only [realTriangularMatrix_lower _ _ h]; fun_prop

theorem det_realTriangularMatrix (a : V k) (z : C₀ k) : (realTriangularMatrix a z).det = ∏ i, a i := by
  have h : (realTriangularMatrix a z).IsUpperTriangular := fun _ _ h => realTriangularMatrix_lower _ _ h
  simp [Matrix.det_of_isUpperTriangular h]

/-- Shift the old positions down and right, or take a new position in row zero. -/
def realRowIndex (k : ℕ) : UpperEntryPair k ⊕ Fin k → UpperEntryPair (k+1)
  | .inl ij => ⟨(ij.val.1.succ, ij.val.2.succ), Fin.succ_lt_succ_iff.mpr ij.property⟩
  | .inr j => ⟨(0, j.succ), Fin.succ_pos j⟩

theorem realRowIndex_bijective (k : ℕ) : Function.Bijective (realRowIndex k) := by
  constructor
  · intro i j h
    cases i <;> cases j <;> simp [realRowIndex, Subtype.ext_iff, Prod.ext_iff] at h ⊢
    · exact h
    · exact absurd h.1 (Fin.succ_ne_zero _).symm
    · exact h
  · rintro ⟨⟨i,j⟩, h⟩
    change i < j at h
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact ⟨.inr j, rfl⟩
      | succ i => exact ⟨.inl ⟨(i,j), Fin.succ_lt_succ_iff.mp h⟩, rfl⟩

/-- The first row gives the second factor in the decomposition of Lebesgue measure. -/
def realMergeRow (k : ℕ) : (C₀ k × V k) ≃ᵐ C₀ (k+1) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryPair k ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.ofBijective _ (realRowIndex_bijective k)))

theorem measurePreserving_realMergeRow (k : ℕ) :
    MeasurePreserving (realMergeRow k) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (Equiv.ofBijective _ (realRowIndex_bijective k))).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : UpperEntryPair k ⊕ Fin k => ℝ))

theorem realMergeRow_apply (z : C₀ k) (v : V k) (i : UpperEntryPair k ⊕ Fin k) :
    realMergeRow k (z,v) (realRowIndex k i) = Sum.elim z v i := by
  let e := Equiv.ofBijective _ (realRowIndex_bijective k)
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryPair k ⊕ Fin k => ℝ)).symm (z,v)
  change (Equiv.piCongrLeft (fun _ => ℝ) e f) (e i) = _
  rw [Equiv.piCongrLeft_apply_apply]
  cases i <;> rfl

@[simp] theorem realMergeRow_zero (k : ℕ) : realMergeRow k (0,0) = 0 := by
  ext j
  obtain ⟨i, rfl⟩ := (realRowIndex_bijective k).surjective j
  rw [realMergeRow_apply]
  cases i <;> rfl

theorem continuous_realMergeRow (k : ℕ) : Continuous (realMergeRow k) := by
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := (realRowIndex_bijective k).surjective j
  change Continuous (fun p : C₀ k × V k => realMergeRow k (p.1,p.2) (realRowIndex k i))
  cases i <;> simp only [realMergeRow_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem continuous_realMergeRow_symm (k : ℕ) : Continuous (realMergeRow k).symm := by
  have hf : (fun y => (realMergeRow k).symm y) = fun y =>
      (fun i => y (realRowIndex k (.inl i)), fun j => y (realRowIndex k (.inr j))) := by
    funext y
    obtain ⟨⟨z, v⟩, rfl⟩ := (realMergeRow k).surjective y
    rw [MeasurableEquiv.symm_apply_apply]
    simp only [realMergeRow_apply, Sum.elim_inl, Sum.elim_inr]
  change Continuous (fun y => (realMergeRow k).symm y)
  rw [hf]
  fun_prop

theorem realTriangularMatrix_mergeRow (a : V (k+1)) (z : C₀ k) (v : V k) :
    realTriangularMatrix a (realMergeRow k (z,v)) =
      realExtendRow (a 0) v (realTriangularMatrix (Fin.tail a) z) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · rename_i j
    rw [realTriangularMatrix_upper _ _ (Fin.succ_pos j), realExtendRow_zero_succ]
    exact realMergeRow_apply z v (.inr j)
  · simp [Fin.succ_pos]
  · rename_i i j
    rw [realExtendRow_succ_succ]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [realTriangularMatrix_upper _ _ (Fin.succ_lt_succ_iff.mpr hij),
        realTriangularMatrix_upper _ _ hij]
      exact realMergeRow_apply z v (.inl ⟨(i,j), hij⟩)
    · rw [realTriangularMatrix_diag, realTriangularMatrix_diag]; rfl
    · rw [realTriangularMatrix_lower _ _ (Fin.succ_lt_succ_iff.mpr hij),
        realTriangularMatrix_lower _ _ hij]

theorem exists_realSingularFrames_of_isUnit {T : M k} (h : IsUnit T) :
    ∃ x L R, RealSingularFrames T x L R := by
  have h' : IsUnit (T.map Complex.ofReal) := h.map Complex.ofRealHom.mapMatrix
  obtain ⟨y, hy, he⟩ := exists_pos_singularSquares h'
  let x := fun i => Real.sqrt (y i)
  have hxy : x ^ 2 = y := funext fun i => Real.sq_sqrt (hy i).le
  refine ⟨x, exists_realSingularFrames (fun i => Real.sqrt_pos.mpr (hy i)) ?_⟩
  rw [hxy]
  exact he

/-- Continuous lift of the polar factor on a triangular slice, equal to one
at its diagonal matrix. -/
structure IsSpinTriangular (a : V k) (s : C₀ k → RealCliffordSpin k) : Prop where
  continuous : Continuous s
  zero : s 0 = 1
  proj (z : C₀ k) : (πₛ k (s z)).val = realPolar (realTriangularMatrix a z)

theorem exists_spinTriangular {a : V k} (ha : ∀ i, 0 < a i) : ∃ s, IsSpinTriangular a s := by
  have hd (z : C₀ k) : 0 < (realTriangularMatrix a z).det := by
    rw [det_realTriangularMatrix]
    exact prod_pos fun i _ => ha i
  have hu (z : C₀ k) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd z).ne')
  have hc : Continuous (realTriangularMatrix a) :=
    continuous_realTriangularMatrix.comp (continuous_const.prodMk continuous_id)
  let U : C(C₀ k, specialOrthogonalGroup (Fin k) ℝ) :=
    ⟨fun z => ⟨realPolar (realTriangularMatrix a z), mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' _ _).mpr (realPolar_orthogonal (hu z)), realPolar_det_pos (hd z)⟩⟩,
      (continuous_realPolar hc hu).subtype_mk _⟩
  have hU : πₛ k 1 = U 0 := by
    rw [map_one]
    apply Subtype.ext
    change 1 = realPolar (realTriangularMatrix a 0)
    rw [realTriangularMatrix_zero, realPolar_posDef (posDef_diagonal_iff.mpr ha)]
  obtain ⟨s, ⟨hs, he⟩, _⟩ := (realCliffordSpinProjection_isCoveringMap k).existsUnique_continuousMap_lifts
    U 0 1 hU
  exact ⟨s, s.continuous, hs, fun z => congrArg Subtype.val (congrFun he z)⟩

variable {a : Fin (k+1) → ℝ} {s : (UpperEntryPair (k+1) → ℝ) → RealCliffordSpin (k+1)}
  {s' : (UpperEntryPair k → ℝ) → RealCliffordSpin k}

theorem IsSpinTriangular.row (hs : IsSpinTriangular a s) (z : C₀ k) :
    IsSpinRow (a 0) (realTriangularMatrix (Fin.tail a) z) (fun w => s (realMergeRow k (z,w))) := by
  refine ⟨hs.continuous.comp ((continuous_realMergeRow k).comp (continuous_const.prodMk continuous_id)),
    fun w => ?_⟩
  rw [hs.proj, realTriangularMatrix_mergeRow]

theorem IsSpinTriangular.zero_row (hs : IsSpinTriangular a s) (ha : ∀ i, 0 < a i)
    (hs' : IsSpinTriangular (Fin.tail a) s') (z : C₀ k) :
    s (realMergeRow k (z,0)) = realSpinBlock (s' z) := by
  have hc : Continuous (fun y => s (realMergeRow k (y,0))) :=
    hs.continuous.comp ((continuous_realMergeRow k).comp (continuous_id.prodMk continuous_const))
  have hc' : Continuous (fun y => realSpinBlock (s' y)) := continuous_realSpinBlock.comp hs'.continuous
  apply congrFun (a := z)
  refine (realCliffordSpinProjection_isCoveringMap (k+1)).eq_of_comp_eq hc hc' ?_ 0
    (by simp [hs.zero, hs'.zero])
  funext y
  apply Subtype.ext
  have hu : IsUnit (realTriangularMatrix (Fin.tail a) y) := by
    rw [isUnit_iff_isUnit_det, det_realTriangularMatrix]
    exact isUnit_iff_ne_zero.mpr (prod_pos fun i _ => ha i.succ).ne'
  obtain ⟨x, L, R, h⟩ := exists_realSingularFrames_of_isUnit hu
  simp only [Function.comp_apply, hs.proj, realTriangularMatrix_mergeRow, h.polar_zero_row (ha 0),
    realSpinBlock_proj, hs'.proj]

end Langlands.KazhdanPatterson.KPArchRadial
