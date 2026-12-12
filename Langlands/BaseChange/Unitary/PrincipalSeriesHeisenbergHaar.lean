import Langlands.BaseChange.Unitary.PrincipalSeriesHeisenbergShell
import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalHaar
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof

/-!
# Haar measure on a Heisenberg group with coordinates in `E × L`

Let `E` and `L` be nonarchimedean local fields and `H` a topological group. A *Heisenberg chart*
is a homeomorphism `P : E × L ≃ₜ H` with a function `τ : E → E → L` such that

* `P(a, t) P(a', t') = P(a + a', t + t' + τ(a, a'))`, and
* `ord_L τ(a, a') ≥ ord_E a + ord_E a'`.

The root group of a multipliable root in the quasi-split unitary group in three variables has
such coordinates, with `E/L` the quadratic extension.

This module shows that the sets `P(S_k)`, for the levels `S_k` of the module
`PrincipalSeriesHeisenbergShell`, are compact open subgroups exhausting `H`
(`IsChart.levelSubgroup`), so that a closed subgroup of `G` with such a chart is unimodular
(`IsChart.isUnimodularModulus`). The image of the product of additive Haar measures of `E` and
`L` is a left Haar measure on `H` (`IsChart.isHaarMeasure_map`). For a closed subgroup
`U` of `G` with a chart sending `S_0` onto `U ∩ K`, it is the normalized Haar measure
`levelHaarOn K U` when the Haar measures of `E` and `L` give the valuation rings volume one
(`IsChart.levelHaarOn_eq_map`).
-/

noncomputable section

open MeasureTheory Topology
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

namespace HeisenbergShell

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {H : Type*} [Group H] [TopologicalSpace H]

/-- A **Heisenberg chart** `P : E × L ≃ₜ H` with cocycle `τ`:
`P(a, t) P(a', t') = P(a + a', t + t' + τ(a, a'))` and `ord_L τ(a, a') ≥ ord_E a + ord_E a'`. -/
structure IsChart (P : E × L ≃ₜ H) (τ : E → E → L) : Prop where
  mul_apply : ∀ (a : E) (t : L) (a' : E) (t' : L),
    P (a, t) * P (a', t') = P (a + a', t + t' + τ a a')
  ord_le : ∀ a a' : E, FML.ord E a + FML.ord E a' ≤ FML.ord L (τ a a')

/-- The level sets are compact. -/
theorem isCompact_level (k : ℕ) : IsCompact (level E L k) := by
  rw [level_eq]
  refine IsCompact.prod ?_ ?_
  · have hc : ((uniformizerUnit E : Eˣ) : E) ^ (k / 2) ≠ 0 :=
      pow_ne_zero _ (uniformizerUnit E).ne_zero
    exact (Homeomorph.mulLeft₀ _ hc).isCompact_preimage.mpr
      (IsNonarchimedeanLocalField.isCompact_closedBall E 1)
  · have hc : ((uniformizerUnit L : Lˣ) : L) ^ k ≠ 0 :=
      pow_ne_zero _ (uniformizerUnit L).ne_zero
    exact (Homeomorph.mulLeft₀ _ hc).isCompact_preimage.mpr
      (IsNonarchimedeanLocalField.isCompact_closedBall L 1)

/-- The level sets are open. -/
theorem isOpen_level (k : ℕ) : IsOpen (level E L k) := by
  rw [level_eq]
  exact ((Valuation.isOpen_integer (v := ValuativeRel.valuation E)).preimage
      (continuous_const.mul continuous_id)).prod
    ((Valuation.isOpen_integer (v := ValuativeRel.valuation L)).preimage
      (continuous_const.mul continuous_id))

theorem zero_mem_level (k : ℕ) : ((0 : E), (0 : L)) ∈ level E L k := by
  refine ⟨?_, ?_⟩ <;> simp

namespace IsChart

variable {P : E × L ≃ₜ H} {τ : E → E → L}

theorem tau_zero_left (hP : IsChart P τ) (a : E) : τ 0 a = 0 := by
  have h := hP.ord_le 0 a
  rw [FML.ord_zero, top_add, top_le_iff, FML.ord_eq_top_iff] at h
  exact h

theorem apply_zero (hP : IsChart P τ) : P (0, 0) = 1 := by
  have h := hP.mul_apply 0 0 0 0
  rw [add_zero, add_zero, hP.tau_zero_left, add_zero] at h
  exact mul_eq_left.mp h

theorem symm_one (hP : IsChart P τ) : P.symm 1 = (0, 0) := by
  rw [← hP.apply_zero, Homeomorph.symm_apply_apply]

theorem inv_apply (hP : IsChart P τ) (a : E) (t : L) :
    (P (a, t))⁻¹ = P (-a, -t - τ a (-a)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [hP.mul_apply, add_neg_cancel, show t + (-t - τ a (-a)) + τ a (-a) = 0 by ring,
    hP.apply_zero]

theorem symm_mul (hP : IsChart P τ) (x y : H) :
    P.symm (x * y) = ((P.symm x).1 + (P.symm y).1,
      (P.symm x).2 + (P.symm y).2 + τ (P.symm x).1 (P.symm y).1) := by
  have h := hP.mul_apply (P.symm x).1 (P.symm x).2 (P.symm y).1 (P.symm y).2
  simp only [Prod.mk.eta, Homeomorph.apply_symm_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

theorem symm_inv (hP : IsChart P τ) (x : H) :
    P.symm x⁻¹ = (-(P.symm x).1, -(P.symm x).2 - τ (P.symm x).1 (-(P.symm x).1)) := by
  have h := hP.inv_apply (P.symm x).1 (P.symm x).2
  simp only [Prod.mk.eta, Homeomorph.apply_symm_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

/-- The cocycle is continuous in its second variable. -/
theorem continuous_tau [ContinuousMul H] (hP : IsChart P τ) (a₀ : E) : Continuous (τ a₀) := by
  have h : τ a₀ = fun a => (P.symm (P (a₀, 0) * P (a, 0))).2 := by
    funext a
    rw [hP.mul_apply, Homeomorph.symm_apply_apply, zero_add, zero_add]
  rw [h]
  exact continuous_snd.comp (P.symm.continuous.comp
    (continuous_const.mul (P.continuous.comp (continuous_id.prodMk continuous_const))))

theorem mul_mem_level (hP : IsChart P τ) {k : ℕ} {p p' : E × L} (hp : p ∈ level E L k)
    (hp' : p' ∈ level E L k) : (p.1 + p'.1, p.2 + p'.2 + τ p.1 p'.1) ∈ level E L k := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h1', h2'⟩ := hp'
  refine ⟨le_trans (le_min h1 h1') (FML.ord_add E _ _), ?_⟩
  refine le_trans (le_min (le_trans (le_min h2 h2') (FML.ord_add L _ _)) ?_)
    (FML.ord_add L _ _)
  refine le_trans ?_ (hP.ord_le p.1 p'.1)
  refine le_trans ?_ (add_le_add h1 h1')
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  omega

theorem neg_mem_level (hP : IsChart P τ) {k : ℕ} {p : E × L} (hp : p ∈ level E L k) :
    (-p.1, -p.2 - τ p.1 (-p.1)) ∈ level E L k := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by rwa [FML.ord_neg], ?_⟩
  rw [sub_eq_add_neg]
  refine le_trans (le_min (by rwa [FML.ord_neg]) ?_) (FML.ord_add L _ _)
  rw [FML.ord_neg]
  refine le_trans ?_ (hP.ord_le p.1 (-p.1))
  rw [FML.ord_neg]
  refine le_trans ?_ (add_le_add h1 h1)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  omega

/-- The subgroup `P(S_k)` of `H`. -/
def levelSubgroup (hP : IsChart P τ) (k : ℕ) : Subgroup H where
  carrier := {x | P.symm x ∈ level E L k}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, hP.symm_mul]
    exact hP.mul_mem_level hx hy
  one_mem' := by
    simp only [Set.mem_ofPred_eq, hP.symm_one]
    exact zero_mem_level k
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, hP.symm_inv]
    exact hP.neg_mem_level hx

theorem mem_levelSubgroup (hP : IsChart P τ) (k : ℕ) (x : H) :
    x ∈ hP.levelSubgroup k ↔ P.symm x ∈ level E L k := Iff.rfl

theorem apply_mem_levelSubgroup (hP : IsChart P τ) (k : ℕ) (p : E × L) :
    P p ∈ hP.levelSubgroup k ↔ p ∈ level E L k := by
  rw [mem_levelSubgroup, Homeomorph.symm_apply_apply]

theorem isCompact_levelSubgroup (hP : IsChart P τ) (k : ℕ) :
    IsCompact (hP.levelSubgroup k : Set H) :=
  P.symm.isCompact_preimage.mpr (isCompact_level k)

theorem isOpen_levelSubgroup (hP : IsChart P τ) (k : ℕ) :
    IsOpen (hP.levelSubgroup k : Set H) :=
  (isOpen_level k).preimage P.symm.continuous

theorem levelSubgroup_mono (hP : IsChart P τ) : Monotone hP.levelSubgroup :=
  fun _ _ hkk' _ hx => level_mono hkk' hx

theorem exists_mem_levelSubgroup (hP : IsChart P τ) (x : H) : ∃ k, x ∈ hP.levelSubgroup k :=
  exists_mem_level (P.symm x)

/-- Every compact subset of `H` lies in one of the compact open subgroups `P(S_k)`. -/
theorem exists_levelSubgroup_of_isCompact (hP : IsChart P τ) {C : Set H} (hC : IsCompact C) :
    ∃ k, C ⊆ hP.levelSubgroup k :=
  hC.elim_directed_cover (fun k => (hP.levelSubgroup k : Set H))
    (fun k => hP.isOpen_levelSubgroup k)
    (fun x _ => Set.mem_iUnion.mpr (hP.exists_mem_levelSubgroup x))
    (Monotone.directed_le fun _ _ hkk' => hP.levelSubgroup_mono hkk')

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {U : Subgroup G} {P : E × L ≃ₜ U}
  {τ : E → E → L}

/-- A subgroup with a Heisenberg chart is a limit of compact subgroups. -/
theorem isLimitOfCompactSubgroups (hP : IsChart P τ) :
    Jacquet.Localization.IsLimitOfCompactSubgroups U := by
  intro C hC
  obtain ⟨k, hk⟩ := hP.exists_levelSubgroup_of_isCompact hC
  exact ⟨hP.levelSubgroup k, hP.isCompact_levelSubgroup k, hk⟩

/-- **A closed subgroup with a Heisenberg chart is unimodular.** -/
theorem isUnimodularModulus [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (hU : IsClosed (U : Set G))
    (hP : IsChart P τ) : Aubert.General.IsUnimodularModulus U hU :=
  Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups U hU
    hP.isLimitOfCompactSubgroups

end Subgroup

section Measure

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]

/-- Left multiplication by `P(a₀, t₀)` in coordinates preserves the product of additive Haar
measures. -/
theorem measurePreserving_mul_left [ContinuousMul H] (hP : IsChart P τ)
    (μE : Measure E) [μE.IsAddLeftInvariant] [SFinite μE]
    (μL : Measure L) [μL.IsAddLeftInvariant] [SFinite μL] (a₀ : E) (t₀ : L) :
    MeasurePreserving (fun p : E × L => (a₀ + p.1, t₀ + p.2 + τ a₀ p.1))
      (μE.prod μL) (μE.prod μL) := by
  refine (measurePreserving_add_left μE a₀).skew_product (g := fun a t => t₀ + t + τ a₀ a)
    ?_ (ae_of_all _ fun a => ?_)
  · exact (measurable_const.add measurable_snd).add
      ((hP.continuous_tau a₀).measurable.comp measurable_fst)
  · have : (fun t => t₀ + t + τ a₀ a) = fun t => (t₀ + τ a₀ a) + t := by
      funext t
      exact add_right_comm _ _ _
    rw [this]
    exact map_add_left_eq_self μL _

variable [MeasurableSpace H] [BorelSpace H]

/-- The image of a product of additive Haar measures under a Heisenberg chart is left
invariant. -/
theorem isMulLeftInvariant_map [ContinuousMul H] (hP : IsChart P τ)
    (μE : Measure E) [μE.IsAddLeftInvariant] [SFinite μE]
    (μL : Measure L) [μL.IsAddLeftInvariant] [SFinite μL] :
    ((μE.prod μL).map P).IsMulLeftInvariant := by
  constructor
  intro x
  rw [Measure.map_map (measurable_const_mul x) P.measurable]
  have hcomp : ((x * ·) ∘ P) = P ∘ fun p : E × L =>
      ((P.symm x).1 + p.1, (P.symm x).2 + p.2 + τ (P.symm x).1 p.1) := by
    funext p
    have h := hP.mul_apply (P.symm x).1 (P.symm x).2 p.1 p.2
    simp only [Prod.mk.eta, Homeomorph.apply_symm_apply] at h
    exact h
  rw [hcomp, ← Measure.map_map P.measurable
    (hP.measurePreserving_mul_left μE μL (P.symm x).1 (P.symm x).2).measurable,
    (hP.measurePreserving_mul_left μE μL (P.symm x).1 (P.symm x).2).map_eq]

/-- **The image of a product of additive Haar measures under a Heisenberg chart is a left Haar
measure.** -/
theorem isHaarMeasure_map [IsTopologicalGroup H] (hP : IsChart P τ)
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure] :
    ((μE.prod μL).map P).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map (μE.prod μL) P
  toIsMulLeftInvariant := hP.isMulLeftInvariant_map μE μL
  toIsOpenPosMeasure := P.continuous.isOpenPosMeasure_map P.surjective

end Measure

section Normalization

attribute [local instance] PrincipalSeries.subgroupMeasurableSpace

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {U : Subgroup G} {P : E × L ≃ₜ U} {τ : E → E → L}

/-- **The normalized Haar measure of a subgroup with a Heisenberg chart.** If `P` sends the
level `S_0 = O_E × O_L` onto `U ∩ K` and the additive Haar measures `μ_E`, `μ_L` give the
valuation rings volume one, then `P` carries `μ_E × μ_L` to the Haar measure of `U` giving
`U ∩ K` volume one. -/
theorem levelHaarOn_eq_map (K : Shimura.CompactOpenLevel G) (hU : IsClosed (U : Set G))
    (hP : IsChart P τ) (hPK : ∀ p : E × L, ((P p : U) : G) ∈ K.subgroup ↔ p ∈ level E L 0)
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure]
    (hμE : μE ((ValuativeRel.valuation E).integer : Set E) = 1)
    (hμL : μL ((ValuativeRel.valuation L).integer : Set L) = 1) :
    PrincipalSeries.levelHaarOn K U hU = (μE.prod μL).map P := by
  have := PrincipalSeries.locallyCompactSpace_of_isClosed hU
  have : SecondCountableTopology U := P.symm.secondCountableTopology
  have := hP.isHaarMeasure_map μE μL
  have key := Measure.isMulLeftInvariant_eq_smul ((μE.prod μL).map P)
    (PrincipalSeries.levelHaarOn K U hU)
  have hmeas := PrincipalSeries.measurableSet_level (H := U) K
  have hK : (μE.prod μL).map P {h : U | (h : G) ∈ K.subgroup} = 1 := by
    rw [Measure.map_apply P.measurable hmeas]
    have hpre : P ⁻¹' {h : U | (h : G) ∈ K.subgroup} = level E L 0 := by
      ext p
      exact hPK p
    rw [hpre, measure_level μE μL hμE hμL 0]
    simp
  have hc := congrArg (fun μ : Measure U => μ {h : U | (h : G) ∈ K.subgroup}) key
  simp only [Measure.smul_apply, PrincipalSeries.levelHaarOn_level, hK, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hc
  have hc1 : Measure.haarScalarFactor ((μE.prod μL).map P)
      (PrincipalSeries.levelHaarOn K U hU) = 1 := by
    exact_mod_cast hc.symm
  rw [key, hc1, one_smul]

/-- Integrals for the normalized Haar measure of `U` in Heisenberg coordinates. -/
theorem integral_levelHaarOn (K : Shimura.CompactOpenLevel G) (hU : IsClosed (U : Set G))
    (hP : IsChart P τ) (hPK : ∀ p : E × L, ((P p : U) : G) ∈ K.subgroup ↔ p ∈ level E L 0)
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure]
    (hμE : μE ((ValuativeRel.valuation E).integer : Set E) = 1)
    (hμL : μL ((ValuativeRel.valuation L).integer : Set L) = 1) (f : U → ℂ) :
    ∫ x, f x ∂(PrincipalSeries.levelHaarOn K U hU) = ∫ p, f (P p) ∂(μE.prod μL) := by
  rw [hP.levelHaarOn_eq_map K hU hPK μE μL hμE hμL, P.measurableEmbedding.integral_map]

/-- Integrability for the normalized Haar measure of `U` in Heisenberg coordinates. -/
theorem integrable_levelHaarOn_iff (K : Shimura.CompactOpenLevel G) (hU : IsClosed (U : Set G))
    (hP : IsChart P τ) (hPK : ∀ p : E × L, ((P p : U) : G) ∈ K.subgroup ↔ p ∈ level E L 0)
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure]
    (hμE : μE ((ValuativeRel.valuation E).integer : Set E) = 1)
    (hμL : μL ((ValuativeRel.valuation L).integer : Set L) = 1) (f : U → ℂ) :
    Integrable f (PrincipalSeries.levelHaarOn K U hU) ↔
      Integrable (fun p => f (P p)) (μE.prod μL) := by
  rw [hP.levelHaarOn_eq_map K hU hPK μE μL hμE hμL, P.measurableEmbedding.integrable_map_iff]
  rfl

end Normalization

end IsChart

end HeisenbergShell

end Langlands.BaseChange.Unitary
