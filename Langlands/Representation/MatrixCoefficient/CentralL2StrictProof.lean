import Langlands.Representation.MatrixCoefficient.CentralL2StrictStatement
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Analysis.Local.ModularCompactAverage
import Langlands.Analysis.Local.ModularCharacterTriviality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Langlands.Representation.MatrixCoefficient.CentralL2ComparisonProof

/-! # A locally constant central L² function with no open stabilizer -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Langlands.Renard.CompactRepresentation

open Induction

namespace CentralL2Strict

local notation "D" => DihedralGroup 0
local notation "H" => DihedralGroup 3
local notation "G" => D × (ℕ → H)
local notation "Q" => G ⧸ Subgroup.center G

local instance : TopologicalSpace D := ⊥
local instance : DiscreteTopology D := ⟨rfl⟩
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩

local instance : Countable D := by
  let : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exact Countable.of_equiv _ DihedralGroup.equivSum.symm

theorem center_trivial {z : G} (hz : z ∈ Subgroup.center G) : z = 1 := by
  rw [Subgroup.center_prod, Subgroup.center_pi, DihedralGroup.center_eq_bot_of_zero] at hz
  have h3 : Subgroup.center H = ⊥ :=
    DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)
  refine Prod.ext (Subgroup.mem_bot.mp hz.1) (funext fun n => ?_)
  have hn : z.2 n ∈ Subgroup.center H := hz.2 n (Set.mem_univ _)
  rw [h3] at hn
  exact Subgroup.mem_bot.mp hn

/-- The compact open fibre at a point of the discrete factor. -/
def slice (d : D) : Set G := {d} ×ˢ Set.univ

theorem slice_open (d : D) : IsOpen (slice d) :=
  (isOpen_discrete _).prod isOpen_univ

theorem slice_compact (d : D) : IsCompact (slice d) :=
  isCompact_singleton.prod isCompact_univ

theorem modular_eq_one (g : G) : Measure.modularCharacter g = 1 := by
  let ν : Measure G := Measure.haar
  have h := ModularCompactAverage.measure_preimage_conj ν g (slice_open 1).measurableSet
  have hs : (fun x => g⁻¹ * x * g) ⁻¹' slice 1 = slice 1 := by
    ext x
    simp [slice, mul_eq_one_iff_eq_inv]
  rw [hs] at h
  have hpos := (slice_open 1).measure_pos ν ⟨1, rfl, Set.mem_univ _⟩
  have hfin := (slice_compact 1).measure_lt_top (μ := ν)
  exact ENNReal.coe_injective ((ENNReal.mul_eq_right hpos.ne' hfin.ne).mp h.symm)

theorem ambient_right : (Measure.haar : Measure G).IsMulRightInvariant :=
  ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one modular_eq_one _

theorem quotient_right : (Measure.haar : Measure Q).IsMulRightInvariant :=
  Haar.centralQuotient_isMulRightInvariant modular_eq_one _

local notation "χ₀" => (1 : Subgroup.center G →* ℂˣ)

theorem unitary (z : Subgroup.center G) : ‖(χ₀ z : ℂ)‖ = 1 := by simp

/-- On each discrete slice, inspect a single coordinate of the compact factor. -/
def test (e : D ≃ ℕ) : CentralCovariantFunctions χ₀ := by
  let f : G → ℂ := fun x => if x.2 (e x.1) = 1 then ((2 : ℂ)⁻¹) ^ (e x.1) else 0
  refine ⟨f, ?_⟩
  intro z x
  change f ((z : G) * x) = (χ₀ z : ℂ) * f x
  simp [center_trivial z.property]

theorem test_locallyConstant (e : D ≃ ℕ) : IsLocallyConstant (test e).val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hd : ∀ᶠ y : G in 𝓝 x, y.1 = x.1 :=
    ((isOpen_discrete ({x.1} : Set D)).preimage continuous_fst).mem_nhds rfl
  have hcoord : Continuous (fun y : G => y.2 (e x.1)) := by fun_prop
  have hk : ∀ᶠ y : G in 𝓝 x, y.2 (e x.1) = x.2 (e x.1) :=
    ((isOpen_discrete ({x.2 (e x.1)} : Set H)).preimage hcoord).mem_nhds rfl
  filter_upwards [hd, hk] with y hyd hyk
  simp only [test, hyd, hyk]

/-- The image of the slice over `d` in the central quotient. -/
def fibre (d : D) : Set Q := Set.range (fun k : ℕ → H => QuotientGroup.mk (d, k))

theorem fibre_compact (d : D) : IsCompact (fibre d) :=
  isCompact_range (QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_id))

theorem fibre_mass (μ : Measure Q) [μ.IsHaarMeasure] (d : D) :
    μ.real (fibre d) = μ.real (fibre 1) := by
  let a : Q := QuotientGroup.mk (d, (1 : ℕ → H))
  have ha (k : ℕ → H) : a * QuotientGroup.mk ((1 : D), k) = QuotientGroup.mk (d, k) := by
    simp [a, ← QuotientGroup.mk_mul, Prod.mk_mul_mk]
  have h : (fun q => a * q) ⁻¹' fibre d = fibre 1 := by
    ext q
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, mul_left_cancel ((ha k).trans hk)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (ha k).symm⟩
  rw [measureReal_def, measureReal_def, ← measure_preimage_mul μ a (fibre d), h]

private theorem test_bound (e : D ≃ ℕ) (d : D) (q : Q) (hq : q ∈ fibre d) :
    ‖centralCovariantNorm χ₀ unitary (test e) q ^ 2‖ ≤ (((2 : ℝ)⁻¹) ^ 2) ^ (e d) := by
  obtain ⟨k, rfl⟩ := hq
  rw [centralCovariantNorm_mk, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, Nat.mul_comm,
    pow_mul]
  by_cases hk : k (e d) = 1
  · simp [test, hk, norm_pow]
  · simp [test, hk]

theorem test_memLp (e : D ≃ ℕ) (μ : Measure Q) [μ.IsHaarMeasure] :
    MemLp (centralCovariantNorm χ₀ unitary (test e)) 2 μ := by
  have : IsClosed (Subgroup.center G : Set G) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set G))
  have hc := (centralCovariantNorm_isLocallyConstant χ₀ unitary (test e)
    (test_locallyConstant e)).continuous
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  have hcover : (⋃ d : D, fibre d) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact Set.mem_iUnion.mpr ⟨x.1, x.2, rfl⟩
  rw [← integrableOn_univ, ← hcover]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun d => (hc.pow 2).continuousOn.integrableOn_compact (fibre_compact d)) ?_
  have hs := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ 2) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    ((hs.comp_injective e.injective).mul_right (μ.real (fibre 1)))
  intro d
  rw [← Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← fibre_mass μ d]
  exact norm_setIntegral_le_of_norm_le_const (fibre_compact d).measure_lt_top
    fun q hq => by
      rw [norm_norm]
      exact test_bound e d q hq

/-- Change just coordinate `n` by a reflection. -/
def shift (n : ℕ) : G := (1, fun j => if j = n then DihedralGroup.sr 0 else 1)

theorem shift_tendsto : Tendsto shift atTop (𝓝 1) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop j] with n hn
  simp [Ne.symm hn]

theorem test_no_open_stabilizer (e : D ≃ ℕ) :
    ¬ ∃ K : OpenSubgroup G, ∀ k : K, ∀ x : G, (test e).val (x * (k : G)) = (test e).val x := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := (shift_tendsto.eventually (K.isOpen.mem_nhds K.one_mem)).exists
  have h := hK ⟨shift n, hn⟩ (e.symm n, 1)
  have hne : (DihedralGroup.sr 0 : H) ≠ 1 := by
    intro he
    cases he
  simp [test, shift, hne] at h
  exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) h.symm

set_option maxHeartbeats 800000 in
private theorem strict : CentralL2StrictStatement := by
  let μ : Measure Q := Measure.haar
  have : μ.IsMulRightInvariant := quotient_right
  refine ⟨inferInstance, inferInstance, inferInstance, Measure.haar, inferInstance,
    ambient_right, μ, inferInstance, quotient_right, ?_⟩
  obtain ⟨e⟩ : Nonempty (D ≃ ℕ) := nonempty_equiv_of_countable
  let f : CentralLocallyConstantL2 χ₀ unitary μ :=
    ⟨test e, test_locallyConstant e, test_memLp e μ⟩
  obtain ⟨T, hT, hae, him, hsm, htotal⟩ := centralL2Comparison G χ₀ unitary μ
  have hout := mt (him f).mp (test_no_open_stabilizer e)
  have hnsm := mt (hsm f).mp hout
  refine ⟨e, f, T, fun _ _ => rfl, test_no_open_stabilizer e, hout, ?_, hT, hnsm, ?_⟩
  · intro v hv
    exact hout ⟨v, (hT.1 ((hae f _).mpr hv)).symm⟩
  · refine lt_of_le_not_ge ?_ ?_
    · intro w hw
      obtain ⟨g, hg, _⟩ := (htotal w).mp hw
      exact ⟨g, hg⟩
    · intro h
      exact hnsm (h (show T f ∈ T.range.toSubmodule from ⟨f, rfl⟩))

end CentralL2Strict

/-- The literal local-constancy condition of Renard IV.3.1 can give a strictly
larger space in the completion than the smooth vectors. -/
theorem centralL2Strict : CentralL2StrictStatement := CentralL2Strict.strict

end Langlands.Renard.CompactRepresentation
