import Langlands.BaseChange.CyclicJacquetBalancedNormalization
import Langlands.BaseChange.ParahoricOrderSliceCompactJacquetTrace
import Langlands.BaseChange.SatakeBlockConstantTerm
import Langlands.BaseChange.TwistedPaleyWienerReduction

/-! # The cyclic compact trace on a parahoric order slice -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRectangularParameters
open Correspondence JacquetLanglands RankinSelberg TwistedVanDijk Classical

universe u v

section Terms

variable {N : ℕ} (B C : BlockShape (N + 1)) (w : MinimalRepresentatives B C)
  (d : Fin B.length → ℕ)

/-- An order-slice term survives when each Levi block and its determinant order
are divisible by `r` and each nonzero table entry is `r`. -/
def CyclicOrderSliceTermSupport (r : ℕ) : Prop :=
  ∀ i, r ∣ B.size i ∧ r ∣ d i ∧ ∀ j, (parahoricOrderSliceBlockShape B C w i).size j = r

/-- The surviving weight after the half modulus and the cut shifts are combined. -/
def cyclicOrderSliceTerm (q n r : ℕ) : ℂ :=
  if CyclicOrderSliceTermSupport B C w d r then
    (((q : ℝ) ^ (∑ i, ((((N + 1 : ℕ) : ℝ) - n) / 2 + balancedTargetPrefix r i) *
      (d i : ℝ)) : ℝ) : ℂ)
  else 0

private theorem productWeights (q n r : ℕ) (hq : 0 < (q : ℝ)) :
    parahoricOrderSliceOrderWeight B q (fun i => (d i : ℤ)) *
        (∏ i, (((((q : ℝ) ^ (-(d i : ℤ))) ^
          (balancedTargetExponent n r i) : ℝ) : ℂ)) *
          (Real.sqrt ((q : ℝ) ^ (((B.size i : ℤ) - (B.size i / r : ℕ)) * (d i : ℤ))) : ℂ)) =
      (((q : ℝ) ^ (∑ i, ((((N + 1 : ℕ) : ℝ) - n) / 2 + balancedTargetPrefix r i) *
        (d i : ℝ)) : ℝ) : ℂ) := by
  simp only [parahoricOrderSliceOrderWeight, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le, ← Complex.ofReal_mul, ← Complex.ofReal_prod, ← Real.rpow_add hq,
    ← Real.rpow_sum_of_pos hq]
  congr 2
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [balancedTargetExponent, cyclicSteinbergCutExponent]
  ring

end Terms

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {m r d : ℕ} (h : m + 1 = r * (d + 1))
  (hr : 0 < r) (κ : F.Carrierˣ →* Circle)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option hygiene false in
local notation "ρ" => inducedSteinberg.{u, v} F h (Circle.toUnits (κ ϖ))

set_option hygiene false in
local notation "J" B => (T).normalizedJacquet B ρ

set_option hygiene false in
local notation "D" B => kappaNormalizedJacquetEnd B hA

set_option hygiene false in
local notation "L" => (rotationParahoric hπ (columnShape h hr)).toSubgroup

variable [MeasurableSpace K] [BorelSpace K] (μF : Measure K) [μF.IsAddHaarMeasure]
  (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hρ : IsAdmissible ρ)

set_option maxHeartbeats 10000000 in
include hρ in
private theorem orderSliceTerm_trace
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (hfix : ∀ x ∈ fixedVectors ρ L, A x = x)
    (B C : BlockShape (m + 1)) (hJ : IsAdmissible (J B))
    (hfin : IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi K)) (J B).asModule)
    (w : MinimalRepresentatives B C) (k : Fin B.length → ℕ) :
    parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (k i : ℤ)) *
        twistedDistribution (orbitalDescentLeviHaar K B) (J B) hJ (D B)
          (parahoricOrderSliceLeviTensor B C w (fun i => (k i : ℤ))) =
      cyclicOrderSliceTerm B C w k (T).residueCardinality (d + 1) r := by
  classical
  by_cases hdiv : ∀ i, r ∣ B.size i
  · have hB : ∃ (l : ℕ) (s : Fin l → ℕ) (hs : ∑ i, (s i + 1) = m + 1),
        succBlockShape s hs = B := by
      let s (i : Fin B.length) := B.size i - 1
      have hs (i : Fin B.length) : s i + 1 = B.size i := Nat.sub_add_cancel (B.positive i)
      have hsum : ∑ i, (s i + 1) = m + 1 := by simp only [hs, B.sum_eq]
      exact ⟨B.length, s, hsum, BlockShape.ext_of_size rfl hs⟩
    obtain ⟨l, s, hs, rfl⟩ := hB
    let B := succBlockShape s hs
    let μi : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) K) :=
      fun i => sphericalHaar F (s i)
    let : ∀ i, (μi i).IsHaarMeasure := fun i =>
      inferInstanceAs (sphericalHaar F (s i)).IsHaarMeasure
    have hμi (i : Fin B.length) : μi i (standardMaximalCompact K (B.size i)) = 1 := by
      change sphericalHaar F (s i) (standardMaximalCompact K (s i + 1)) = 1
      rw [← coe_sphericalOpenSubgroup F (s i)]
      exact sphericalHaar_self F (s i)
    have hμ : orbitalDescentLeviHaar K B = Measure.pi μi :=
      orbitalDescentLeviHaar_eq_pi_sphericalHaar F hs
    have hTheo := cyclicJacquetBalancedNormalization.{u, v} F hπ h hr B κ μF μi A hA hJ
      hμF hμi hker hfin hρ hfix hdiv (parahoricOrderSliceBlockShape B C w)
      (fun i => parahoricOrderSliceOrderUnit (F := K) (k i : ℤ))
    let : (orbitalDescentLeviHaar K B).IsHaarMeasure :=
      orbitalDescentLeviHaar_isHaarMeasure K B
    have hMeasure := TwistedLeviPaleyWiener.twistedDistribution_congr_measure hμ (J B) hJ (D B)
    rw [hMeasure]
    change _ * twistedDistribution (Measure.pi μi) (J B) hJ (D B)
      (SchwartzBruhat.piTensor _) = _
    rw [hTheo]
    have hk (i : Fin B.length) :
        (T).ord (parahoricOrderSliceOrderUnit (F := K) (k i : ℤ) : K) = k i :=
      ord_parahoricOrderSliceOrderUnit (F := K) _
    simp only [hk, Int.natCast_nonneg, true_and, Int.natCast_dvd_natCast]
    by_cases hOn : CyclicOrderSliceTermSupport B C w k r
    · have hYes (i : Fin B.length) :
          (∀ j, (parahoricOrderSliceBlockShape B C w i).size j = r) ∧ r ∣ k i :=
        ⟨(hOn i).2.2, (hOn i).2.1⟩
      rw [cyclicOrderSliceTerm, ite_eq_left hOn]
      have hq : 0 < ((T).residueCardinality : ℝ) :=
        by exact_mod_cast Nat.zero_lt_one.trans (T).residueCardinality_gt_one
      refine Eq.trans ?_ (productWeights B k (T).residueCardinality (d + 1) r hq)
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left (hYes i))
    · have hBad : ∃ i, ¬ ((∀ j, (parahoricOrderSliceBlockShape B C w i).size j = r) ∧ r ∣ k i) := by
        by_contra! hAll
        exact hOn (fun i => ⟨hdiv i, (hAll i).2, (hAll i).1⟩)
      obtain ⟨i, hi⟩ := hBad
      rw [cyclicOrderSliceTerm, ite_eq_right hOn,
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  · have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
    have hz := (cyclicJacquetTraceReduction.{u, v} F h B ϖ κ hr (orbitalDescentLeviHaar K B)
      A hA hJ ho hker hfin).1 hdiv
    rw [hz, LinearMap.zero_apply, mul_zero, cyclicOrderSliceTerm]
    exact (ite_eq_right (fun hs => hdiv fun i => (hs i).1)).symm

local instance : Fintype (BlockShape (m + 1)) := Fintype.ofFinite _

/-- The compact cyclic Steinberg trace on a full order slice is an alternating
sum over Levi shapes, double-coset tables and obtuse determinant orders. -/
def CyclicJacquetCompactOrderSliceStatement
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (hJ : ∀ B : BlockShape (m + 1), IsAdmissible (J B))
    (Θ : ∀ B : BlockShape (m + 1), B.Levi K → ℂ) : Prop :=
  have := ‹μF.IsAddHaarMeasure›;
  have := ‹BorelSpace K›;
  Continuous κ →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  μF.real (𝒪[K] : Set K) = 1 →
  μ (standardMaximalCompact K (m + 1)) = 1 →
  (∀ x ∈ fixedVectors ρ L, A x = x) →
  (∀ B, IsTwistedCharacterFunction (J B) (hJ B) (D B) (Θ B)) →
  (∀ B : BlockShape (m + 1), IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi K))
    (J B).asModule) →
  ∀ (C : BlockShape (m + 1)) (a : Kˣ),
    twistedDistribution μ ρ hρ A
        (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) (parahoricOrderSliceTest C a)) =
      ∑ B : BlockShape (m + 1), (-1 : ℂ) ^ B.cuts.card *
        ∑ w : MinimalRepresentatives B C,
          ∑ k ∈ parahoricOrderSliceObtuseOrders B ((T).ord (a : K)),
            cyclicOrderSliceTerm B C w (fun i => (k i).val) (T).residueCardinality (d + 1) r

set_option maxHeartbeats 12000000 in
theorem cyclicJacquetCompactOrderSlice
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (hJ : ∀ B : BlockShape (m + 1), IsAdmissible (J B))
    (Θ : ∀ B : BlockShape (m + 1), B.Levi K → ℂ) :
    CyclicJacquetCompactOrderSliceStatement.{u, v} F hπ h hr κ μF A hA hρ μ hJ Θ := by
  classical
  intro hcont hker hμF hμ hfix hΘ hfin C a
  have hκK (g : GeneralLinear (m + 1) K) (hg : g ∈ standardMaximalCompact K (m + 1)) :
      κ (determinant g) = 1 := by
    have hdet := (T).determinantNorm_eq_one_of_mem_compact (m + 1)
      (standardMaximalCompact K (m + 1)) (isCompact_standardMaximalCompact K (m + 1)) g hg
    have ho : (T).ord (determinant g : K) = 0 :=
      (ord_eq_zero_iff_mem_ker_normalizedAbsUnits (determinant g)).mpr hdet
    apply (hker _).mpr
    rw [ho]
    exact dvd_zero _
  have ht := parahoricOrderSliceCompactJacquetTrace F ρ hρ κ A hA
    hcont hκK hJ Θ hΘ hfin μ hμ hπ C a
  refine ht.trans (Finset.sum_congr rfl fun B _ => congrArg ((-1 : ℂ) ^ B.cuts.card * ·) ?_)
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => ?_
  exact orderSliceTerm_trace.{u, v} F hπ h hr κ μF A hA hρ hμF hker hfix B C
    (hJ B) (hfin B) w (fun i => (k i).val)

end Langlands.BaseChange.CyclicJacquetTableRefinement
