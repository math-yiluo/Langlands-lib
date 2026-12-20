import Langlands.Covering.KazhdanPatterson.KPTraceSpinColumn

/-! # Adjoining a fixed first coordinate to a spin rotation -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix CliffordAlgebra
open Langlands.QuadraticForm (cliffordOrthogonalBasis)
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation:max "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation:max "V" n:max => (Fin n → ℝ)
local notation:max "Q" n:max => (realSpinForm n)
local notation:max "A" n:max => (CliffordAlgebra (Q n))
local notation:max "πₛ" n:max => (realCliffordSpinProjection n)

/-- Block diagonal matrix with first block `1` and second block `T`. -/
def realBlock (T : M k) := realExtendRow 1 0 T

@[simp] theorem det_realBlock (T : M k) : (realBlock T).det = T.det := by
  rw [realBlock, det_realExtendRow, one_mul]

@[simp] theorem realBlock_one : realBlock (1 : M k) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [realBlock, Matrix.one_apply]
  exact Ne.symm (Fin.succ_ne_zero _)

@[simp] theorem transpose_realBlock (T : M k) : (realBlock T)ᵀ = realBlock Tᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [realBlock]

theorem realBlock_mul_realExtendRow (L T : M k) (a : ℝ) (w : V k) :
    realBlock L * realExtendRow a w T = realExtendRow a w (L * T) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [realBlock, Matrix.mul_apply, Fin.sum_univ_succ]

theorem realExtendRow_mul_realBlock_transpose (R T : M k) (a : ℝ) (w : V k) :
    realExtendRow a w T * (realBlock R)ᵀ = realExtendRow a (R *ᵥ w) (T * Rᵀ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [realBlock, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct, mul_comm]

theorem realBlock_mul (L R : M k) : realBlock (L * R) = realBlock L * realBlock R :=
  (realBlock_mul_realExtendRow L R 1 0).symm

theorem realBlock_orthogonal {R : M k} (h : Rᵀ * R = 1) :
    (realBlock R)ᵀ * realBlock R = 1 := by
  rw [transpose_realBlock, ← realBlock_mul, h, realBlock_one]

theorem RealSingularFrames.extendRow {T L R : M k} {d : V k} (h : RealSingularFrames T d L R)
    (a : ℝ) (w : V k) : realExtendRow a (R *ᵥ w) T =
      realBlock L * realExtendRow a w (diagonal d) * (realBlock R)ᵀ := by
  rw [realBlock_mul_realExtendRow, realExtendRow_mul_realBlock_transpose, ← h.eq]

theorem continuous_realBlock : Continuous (realBlock (k := k)) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [realBlock] <;> fun_prop

private theorem spinForm_dot {m : ℕ} (v : V m) : Q m v = dotProduct v v := by
  simp [realSpinForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- Isometric inclusion in the last `k` coordinates. -/
def realSpinCons (k : ℕ) : (Q k).Isometry (Q (k+1)) where
  toFun v := Fin.cons 0 v
  map_add' v w := by ext i; cases i using Fin.cases <;> simp
  map_smul' a v := by ext i; cases i using Fin.cases <;> simp
  map_app' v := by simp [spinForm_dot, dotProduct, Fin.sum_univ_succ]

/-- Functorial map of Clifford algebras for any real isometric inclusion. -/
theorem involute_realSpinMap {m : ℕ} (f : (Q k).Isometry (Q m)) (x : A k) :
    involute (CliffordAlgebra.map f x) = CliffordAlgebra.map f (involute x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap => simp
  | ι => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem reverse_realSpinMap {m : ℕ} (f : (Q k).Isometry (Q m)) (x : A k) :
    reverse (CliffordAlgebra.map f x) = CliffordAlgebra.map f (reverse x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap => simp
  | ι => simp
  | mul a b ha hb => simp only [map_mul, reverse.map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

local notation "u₀" => (Pi.basisFun ℝ (Fin (k+1)) 0)
local notation "e₀" => (ι (Q (k+1)) u₀)
local notation "Iₛ" => (CliffordAlgebra.map (realSpinCons k))

private theorem realSpinCons_orthogonal (v : V k) :
    QuadraticMap.polar (Q (k+1)) u₀ (realSpinCons k v) = 0 := by
  unfold realSpinForm Matrix.toQuadraticForm'
  simp only [LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply', Matrix.one_mulVec,
    Pi.basisFun_apply]
  simp
  rfl

private theorem realSpinCons_twist (x : A k) : e₀ * Iₛ x = Iₛ (involute x) * e₀ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact (Algebra.commutes r e₀).symm
  | ι v =>
    rw [involute_ι, map_neg, map_apply_ι, ι_mul_ι_comm, realSpinCons_orthogonal,
      map_zero, zero_sub, neg_mul]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

theorem realBlock_mulVec_cons (T : M k) (a : ℝ) (v : V k) :
    realBlock T *ᵥ Fin.cons a v = Fin.cons a (T *ᵥ v) := by
  ext i
  cases i using Fin.cases <;> simp [realBlock, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem spinι_cons (a : ℝ) (v : V k) :
    ι (Q (k+1)) (Fin.cons a v) = a • e₀ + Iₛ (ι (Q k) v) := by
  rw [map_apply_ι, ← map_smul, ← map_add]
  congr 1
  change Fin.cons a v = a • u₀ + (Fin.cons 0 v : V (k+1))
  ext i
  cases i using Fin.cases <;> simp [Pi.basisFun_apply]

private theorem realSpinCons_intertwine (s : RealCliffordSpin k) (w : V (k+1)) :
    Iₛ (unit (Q k) s) * ι (Q (k+1)) w =
      ι (Q (k+1)) (realBlock (πₛ k s).val *ᵥ w) * Iₛ (unit (Q k) s) := by
  obtain ⟨a, v, rfl⟩ : ∃ (a : ℝ) (v : V k), w = Fin.cons a v :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  have he := realSpinCons_twist (unit (Q k) s : A k)
  rw [involute_unit] at he
  rw [realBlock_mulVec_cons, realCliffordSpinProjection_val, LinearMap.toMatrix'_mulVec,
    spinι_cons, spinι_cons, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, he,
    ← map_mul, unit_mul_vector, map_mul]
  rfl

private def realSOBlock (s : specialOrthogonalGroup (Fin k) ℝ) :
    specialOrthogonalGroup (Fin (k+1)) ℝ :=
  ⟨realBlock s.val, mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' _ _).mpr (realBlock_orthogonal
      ((mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp s.property).1)),
      (det_realBlock s.val).trans (mem_specialOrthogonalGroup_iff.mp s.property).2⟩⟩

private def realSpinBlockAux (s : RealCliffordSpin k) : RealCliffordSpin (k+1) := by
  let d := realSOBlock (πₛ k s)
  let r := (realSOIsometry (k+1) d).toLinearEquiv
  refine ⟨⟨Units.map (Iₛ).toMonoidHom (unit (Q k) s), r⟩, ?_, ?_, ?_, ?_⟩
  · change involute (Iₛ (unit (Q k) s)) = Iₛ (unit (Q k) s)
    rw [involute_realSpinMap, involute_unit]
  · change reverse (Iₛ (unit (Q k) s)) * Iₛ (unit (Q k) s) = 1
    rw [reverse_realSpinMap, ← map_mul, reverse_mul_unit, map_one]
  · apply Units.ext
    change (r.det : ℝ) = 1
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', toMatrix_realSOIsometry]
    exact (mem_specialOrthogonalGroup_iff.mp d.property).2
  · exact realSpinCons_intertwine s

private theorem realSpinBlockAux_proj (s : RealCliffordSpin k) :
    (πₛ (k+1) (realSpinBlockAux s)).val = realBlock (πₛ k s).val :=
  toMatrix_realSOIsometry _ _

theorem realSpin_ext {s t : RealCliffordSpin k} (hu : (unit (Q k) s : A k) = unit (Q k) t)
    (hp : (πₛ k s).val = (πₛ k t).val) : s = t := by
  apply Subtype.ext
  apply Prod.ext (Units.ext hu)
  exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective hp)

/-- Spin inclusion covering `realBlock`. -/
def realSpinBlock : RealCliffordSpin k →* RealCliffordSpin (k+1) where
  toFun := realSpinBlockAux
  map_one' := by
    apply realSpin_ext
    · change Iₛ (unit (Q k) 1) = (unit (Q (k+1)) 1 : A (k+1))
      simp
    · rw [realSpinBlockAux_proj, map_one, map_one]
      exact realBlock_one
  map_mul' s t := by
    apply realSpin_ext
    · change Iₛ (unit (Q k) (s * t)) =
        (unit (Q (k+1)) (realSpinBlockAux s * realSpinBlockAux t) : A (k+1))
      rw [map_mul, map_mul (unit _), Units.val_mul, map_mul]
      rfl
    · rw [realSpinBlockAux_proj, map_mul, map_mul]
      change realBlock ((πₛ k s).val * (πₛ k t).val) =
        (πₛ (k+1) (realSpinBlockAux s)).val * (πₛ (k+1) (realSpinBlockAux t)).val
      rw [realSpinBlockAux_proj, realSpinBlockAux_proj, realBlock_mul]

theorem realSpinBlock_unit (s : RealCliffordSpin k) :
    (unit (Q (k+1)) (realSpinBlock s) : A (k+1)) = Iₛ (unit (Q k) s) := rfl

theorem realSpinBlock_proj (s : RealCliffordSpin k) :
    (πₛ (k+1) (realSpinBlock s)).val = realBlock (πₛ k s).val := realSpinBlockAux_proj s

private noncomputable local instance {m : ℕ} : TopologicalSpace (A m) := moduleTopology ℝ (A m)
private local instance {m : ℕ} : Module.Finite ℝ (A m) :=
  Module.Finite.of_basis (cliffordOrthogonalBasis (Q m) (Pi.basisFun ℝ (Fin m)))

private local instance {m : ℕ} : IsTopologicalRing (A m) :=
  IsModuleTopology.isTopologicalRing ℝ (A m)

theorem continuous_realSpinBlock : Continuous (realSpinBlock (k := k)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun s : RealCliffordSpin k =>
    ((unit (Q (k+1)) (realSpinBlock s) : A (k+1)), πₛ (k+1) (realSpinBlock s)))
  apply Continuous.prodMk
  · exact (IsModuleTopology.continuous_of_linearMap (Iₛ).toLinearMap).comp (continuous_realSpinUnit k)
  · apply continuous_induced_rng.mpr
    change Continuous fun s : RealCliffordSpin k => (πₛ (k+1) (realSpinBlock s)).val
    simp only [realSpinBlock_proj]
    exact continuous_realBlock.comp (continuous_subtype_val.comp
      (continuous_realCliffordSpinProjection k))

end Langlands.KazhdanPatterson.KPArchRadial
