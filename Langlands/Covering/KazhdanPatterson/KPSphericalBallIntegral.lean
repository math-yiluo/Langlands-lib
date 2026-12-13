import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner
import Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals

/-! # Translation and dilation on expanding balls -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "q" => (LocalField.residueCardinality F : ℂ)

/-- The order ball of radius `q ^ l` about zero. -/
def orderBall (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l : ℤ) : Set F :=
  {x | ((-l : ℤ) : WithTop ℤ) ≤ FML.ord F x}

lemma eventually_mem_orderBall (x : F) : ∀ᶠ l in atTop, x ∈ orderBall F l := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Eventually.of_forall fun l => by simp [orderBall]
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hx)
  filter_upwards [eventually_ge_atTop (-e)] with l hl
  simp only [orderBall, Set.mem_ofPred_eq, ← he, WithTop.coe_le_coe]
  omega

lemma add_mem_orderBall {l : ℤ} {x y : F} (hx : x ∈ orderBall F l) (hy : y ∈ orderBall F l) :
    x + y ∈ orderBall F l := (le_min hx hy).trans ((FML.ord F).map_add _ _)

lemma mem_orderBall_add_iff {l : ℤ} {x : F} (hx : x ∈ orderBall F l) (y : F) :
    x + y ∈ orderBall F l ↔ y ∈ orderBall F l := by
  refine ⟨fun h => ?_, add_mem_orderBall hx⟩
  have hn : -x ∈ orderBall F l := by simpa only [orderBall, Set.mem_ofPred_eq, FML.ord_neg] using hx
  simpa only [neg_add_cancel_left] using add_mem_orderBall hn h

lemma mem_orderBall_mul_iff {d : F} {e : ℤ} (he : FML.ord F d = e) (l : ℤ) (x : F) :
    d * x ∈ orderBall F (l - e) ↔ x ∈ orderBall F l := by
  simp only [orderBall, Set.mem_ofPred_eq, FML.ord_mul, he]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hx)
  rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
  omega

lemma orderBall_eq_lattice (l : ℤ) : orderBall F l = (FML.lattice F (-l) : Set F) := by
  ext x
  simp only [orderBall, Set.mem_ofPred_eq, SetLike.mem_coe, FML.mem_lattice]

lemma isCompact_orderBall (l : ℤ) : IsCompact (orderBall F l) := by
  rw [orderBall_eq_lattice]
  exact isCompact_lattice _

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

lemma measurableSet_orderBall (l : ℤ) : MeasurableSet (orderBall F l) :=
  (isCompact_orderBall l).measurableSet

/-- Truncation of an additive integral at an integer depth. -/
def ballIntegral (φ : F → ℂ) (l : ℤ) : ℂ := ∫ x in orderBall F l, φ x ∂μ

lemma ballIntegral_add_left (φ : F → ℂ) (x : F) {l : ℤ} (hx : x ∈ orderBall F l) :
    ballIntegral μ (fun y => φ (x + y)) l = ballIntegral μ φ l := by
  unfold ballIntegral
  rw [← integral_indicator (measurableSet_orderBall l), ← integral_indicator (measurableSet_orderBall l)]
  rw [← integral_add_left_eq_self ((orderBall F l).indicator φ) x]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    by_cases h : y ∈ orderBall F l
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_orderBall_add_iff hx y).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((mem_orderBall_add_iff hx y).not.mpr h)]

lemma ballIntegral_mul_left (φ : F → ℂ) {d : F} {e : ℤ} (he : FML.ord F d = e) (l : ℤ) :
    ballIntegral μ (fun x => φ (d * x)) l = q ^ e * ballIntegral μ φ (l - e) := by
  have hd : d ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [he]; exact WithTop.coe_ne_top)
  have ha : (((BaseChange.residueAbsoluteNNReal F d)⁻¹ : NNReal) : ℝ) =
      (LocalField.residueCardinality F : ℝ) ^ e := by
    rw [NNReal.coe_inv]
    change (LocalField.residueNormalizedAbsoluteValue F d)⁻¹ = _
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F he, zpow_neg, inv_inv]
  unfold ballIntegral
  rw [← integral_indicator (measurableSet_orderBall l), ← integral_indicator (measurableSet_orderBall (l-e)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← ha, ← integral_mul_left_scaling μ _ hd]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases h : x ∈ orderBall F l
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_orderBall_mul_iff he l x).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((mem_orderBall_mul_iff he l x).not.mpr h)]

/-- Subtract the shifted integral to cancel a geometric sequence of shells. -/
def ballDifference (n : ℕ) (X : ℂ) (φ : F → ℂ) (l : ℤ) : ℂ :=
  ballIntegral μ φ (l + n) - X * ballIntegral μ φ l

variable (n : ℕ) (X : ℂ)

lemma ballDifference_add_left (φ : F → ℂ) (x : F) : ∀ᶠ l in atTop,
    ballDifference μ n X (fun y => φ (x + y)) l = ballDifference μ n X φ l := by
  filter_upwards [eventually_mem_orderBall x] with l hl
  have hl' : x ∈ orderBall F (l + n) := by
    change ((-(l + n) : ℤ) : WithTop ℤ) ≤ FML.ord F x
    exact le_trans (WithTop.coe_le_coe.mpr (by omega : -(l + (n : ℤ)) ≤ -l)) hl
  rw [ballDifference, ballIntegral_add_left μ _ _ hl', ballIntegral_add_left μ _ _ hl, ballDifference]

lemma ballDifference_mul_left (φ : F → ℂ) {d : F} {e : ℤ} (he : FML.ord F d = e) (l : ℤ) :
    ballDifference μ n X (fun x => φ (d * x)) l = q ^ e * ballDifference μ n X φ (l - e) := by
  rw [ballDifference, ballIntegral_mul_left μ _ he, ballIntegral_mul_left μ _ he,
    ballDifference, show l + n - e = l - e + n by omega]
  ring

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
lemma ballDifference_const_mul (φ : F → ℂ) (a : ℂ) (l : ℤ) :
    ballDifference μ n X (fun x => a * φ x) l = a * ballDifference μ n X φ l := by
  simp only [ballDifference, ballIntegral, integral_const_mul]
  ring

end Langlands.KazhdanPatterson
