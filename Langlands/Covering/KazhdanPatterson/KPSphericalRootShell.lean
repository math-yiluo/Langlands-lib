import Langlands.Covering.KazhdanPatterson.KPSphericalBallIntegral

/-! # Cancellation of the outer shells in a truncated root integral -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "q" => (LocalField.residueCardinality F : ℂ)

/-- The two initial values and the one-step dilation law on the negative shells. -/
structure RootShellLaw (n : ℕ) (d : F) (X A B : ℂ) (φ : F → ℂ) : Prop where
  pos : ∀ x, 0 < FML.ord F x → φ x = A
  unit : ∀ x, FML.ord F x = 0 → φ x = B
  gap : ∀ x, FML.ord F x < 0 → 0 < FML.ord F (d * x) → φ x = 0
  step : ∀ x, FML.ord F x < 0 → FML.ord F (d * x) ≤ 0 →
    φ x = (q ^ n)⁻¹ * X * φ (d * x)

lemma mem_orderBall_neg_one {x : F} : x ∈ orderBall F (-1) ↔ 0 < FML.ord F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [orderBall]
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hx)
  simp only [orderBall, Set.mem_ofPred_eq, ← he, ← WithTop.coe_zero, WithTop.coe_lt_coe,
    WithTop.coe_le_coe]
  omega

lemma mem_orderBall_zero {x : F} : x ∈ orderBall F 0 ↔ 0 ≤ FML.ord F x := by
  simp [orderBall]

lemma orderBall_mono {l k : ℤ} (h : l ≤ k) : orderBall F l ⊆ orderBall F k :=
  fun _ hx => le_trans (WithTop.coe_le_coe.mpr (neg_le_neg h)) hx

variable {n : ℕ} {d : F} {X A B : ℂ} {φ : F → ℂ}

lemma RootShellLaw.outer (hn : 0 < n) (h : RootShellLaw n d X A B φ) (hd : FML.ord F d = ((n : ℤ) : WithTop ℤ)) :
    (orderBall F 0)ᶜ.indicator φ = fun x => (q ^ n)⁻¹ * X *
      (orderBall F (-1))ᶜ.indicator φ (d * x) := by
  funext x
  by_cases hx : 0 ≤ FML.ord F x
  · have hy : 0 < FML.ord F (d * x) := by
      rw [FML.ord_mul, hd]
      have hn : (0 : WithTop ℤ) < ((n : ℤ) : WithTop ℤ) := by exact_mod_cast hn
      exact add_pos_of_pos_of_nonneg hn hx
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (mem_orderBall_zero.mpr hx)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (mem_orderBall_neg_one.mpr hy)), mul_zero]
  rw [Set.indicator_of_mem (show x ∈ (orderBall F 0)ᶜ from mem_orderBall_zero.not.mpr hx)]
  rcases lt_or_ge 0 (FML.ord F (d * x)) with hy | hy
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (mem_orderBall_neg_one.mpr hy)),
      mul_zero, h.gap x (lt_of_not_ge hx) hy]
  · rw [Set.indicator_of_mem (show d * x ∈ (orderBall F (-1))ᶜ from
        mem_orderBall_neg_one.not.mpr (not_lt.mpr hy)), h.step x (lt_of_not_ge hx) hy]

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The volume used for an arbitrary additive Haar measure. -/
def integerVolume : ℂ := ballIntegral μ (fun _ => 1) 0

omit [BorelSpace F] in
lemma integerVolume_ne_zero : integerVolume μ ≠ 0 := by
  have hp : 0 < μ (orderBall F 0) := by
    rw [orderBall_eq_lattice]
    exact (isOpen_lattice _).measure_pos μ ⟨0, (FML.lattice F _).zero_mem⟩
  have hf := (isCompact_orderBall (F := F) 0).measure_lt_top (μ := μ)
  rw [integerVolume, ballIntegral, setIntegral_const, Complex.real_smul, mul_one,
    Complex.ofReal_ne_zero, measureReal_def]
  exact (ENNReal.toReal_pos hp.ne' hf.ne).ne'

lemma ballIntegral_small (π : F) (hπ : FML.ord F π = 1) :
    ballIntegral μ (fun _ => 1) (-1) = q⁻¹ * integerVolume μ := by
  have hs := ballIntegral_mul_left μ (fun _ => 1) (e := 1) (d := π) (by simpa using hπ) 0
  have hq : q ≠ 0 := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (LocalField.residueCardinality_gt_one F)).ne'
  rw [integerVolume, hs, zpow_one, zero_sub, inv_mul_cancel_left₀ hq]

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
lemma ballIntegral_const_mul (φ : F → ℂ) (a : ℂ) (l : ℤ) :
    ballIntegral μ (fun x => a * φ x) l = a * ballIntegral μ φ l := by
  rw [ballIntegral, integral_const_mul, ballIntegral]

omit [μ.IsAddHaarMeasure] in
lemma ballIntegral_outer {l k : ℤ} (h : k ≤ l) (hi : IntegrableOn φ (orderBall F l) μ) :
    ballIntegral μ ((orderBall F k)ᶜ.indicator φ) l = ballIntegral μ φ l - ballIntegral μ φ k := by
  unfold ballIntegral
  rw [setIntegral_indicator (measurableSet_orderBall _).compl, ← Set.sdiff_eq,
    setIntegral_sdiff (measurableSet_orderBall _) hi (orderBall_mono h)]

lemma RootShellLaw.inner (h : RootShellLaw n d X A B φ) (hi : IntegrableOn φ (orderBall F 0) μ) :
    ballIntegral μ φ (-1) = A * (q⁻¹ * integerVolume μ) ∧
    ballIntegral μ φ 0 - ballIntegral μ φ (-1) = B * (integerVolume μ - q⁻¹ * integerVolume μ) := by
  have hs := ballIntegral_small μ _ (LocalField.ord_uniformizer F)
  have hi' : IntegrableOn (fun _ => (1 : ℂ)) (orderBall F 0) μ :=
    continuousOn_const.integrableOn_compact (isCompact_orderBall _)
  constructor
  · rw [← hs, ← ballIntegral_const_mul]
    apply setIntegral_congr_fun (measurableSet_orderBall _)
    exact fun x hx => by rw [h.pos x (mem_orderBall_neg_one.mp hx), mul_one]
  · rw [← hs, ← ballIntegral_outer μ (by decide : (-1 : ℤ) ≤ 0) hi,
      show integerVolume μ = ballIntegral μ (fun _ => 1) 0 from rfl,
      ← ballIntegral_outer μ (by decide : (-1 : ℤ) ≤ 0) hi', ← ballIntegral_const_mul]
    apply setIntegral_congr_fun (measurableSet_orderBall _)
    intro x hx
    dsimp only
    by_cases he : x ∈ (orderBall F (-1))ᶜ
    · have h0 := le_antisymm (le_of_not_gt (mem_orderBall_neg_one.not.mp he)) (mem_orderBall_zero.mp hx)
      rw [Set.indicator_of_mem he, Set.indicator_of_mem he, h.unit x h0, mul_one]
    · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he, mul_zero]

theorem RootShellLaw.ballDifference_eq (h : RootShellLaw n d X A B φ) (hn : 0 < n)
    (hd : FML.ord F d = ((n : ℤ) : WithTop ℤ)) (hi : ∀ l, IntegrableOn φ (orderBall F l) μ)
    {l : ℤ} (hl : 0 ≤ l) :
    ballDifference μ n X φ l = integerVolume μ * (q⁻¹ * (1 - X) * A + (1 - q⁻¹) * B) := by
  have hq : q ≠ 0 := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (LocalField.residueCardinality_gt_one F)).ne'
  have he := ballIntegral_outer μ (by omega : 0 ≤ l + n) (hi (l+n))
  rw [h.outer hn hd, ballIntegral_const_mul, ballIntegral_mul_left μ _ hd, add_sub_cancel_right,
    zpow_natCast, ballIntegral_outer μ (by omega : (-1 : ℤ) ≤ l) (hi l),
    show ∀ y : ℂ, (q ^ n)⁻¹ * X * (q ^ n * y) = X * y from fun y => by
      rw [mul_comm _ X, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hq)]] at he
  obtain ⟨ha, hb⟩ := h.inner μ (hi 0)
  unfold ballDifference
  linear_combination -he + hb + (1 - X) * ha

end Langlands.KazhdanPatterson
