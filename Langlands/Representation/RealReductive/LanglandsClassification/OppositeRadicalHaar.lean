import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalWeightConull

/-! # Opposite Haar and compact probability measure -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set
  _root_.Topology
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N" => P.coverNbar (MonoidHom.id G)
local notation "S" => P.inducingSubgroup
local notation "Q" => G ⧸ S
local notation "mk" => (QuotientGroup.mk : G → Q)

/-- The split coordinate in the factorization `G = K Z_G(A) N`. -/
def inductionSplitCoord (g : G) : P.splitPart :=
  P.splitCoord (P.inducingLevi (P.inducingPart g))

theorem inductionSplitCoord_compact_mul_inducing (k : R.maximalCompact) (s : S) :
    P.inductionSplitCoord ((k : G) * s) = P.splitCoord (P.inducingLevi s) := by
  let g : G := (k : G) * s
  let c := P.compactPart g
  let r := P.inducingPart g
  let z := r * s⁻¹
  have hcr : (c : G) * r = (k : G) * s := P.compactPart_mul_inducingPart g
  have hz : (z : G) = (c : G)⁻¹ * (k : G) := by
    change (r : G) * (s : G)⁻¹ = (c : G)⁻¹ * (k : G)
    rw [← inv_mul_cancel_left (c : G) (r : G), hcr]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hz0 : (z : G) ∈ P.zeroLeviSubgroup := P.mem_zeroLeviSubgroup_of_mem_inducing
    (hz ▸ R.maximalCompact.mul_mem (R.maximalCompact.inv_mem c.property) k.property)
    z.property
  have hL : (P.inducingLevi z : G) = (z : G) :=
    P.inducingLevi_eq hz0.1 P.nilradicalSubgroup.one_mem (mul_one _)
  have hzero := P.splitCoord_of_mem (m := P.inducingLevi z) (hL ▸ hz0)
  have hzs : z * s = r := inv_mul_cancel_right r s
  change P.splitCoord (P.inducingLevi r) = _
  rw [← hzs, map_mul, P.splitCoord_mul, hzero, zero_add]

theorem continuous_inductionSplitCoord : Continuous P.inductionSplitCoord := by
  apply P.isQuotientMap_compact_mul_inducing.continuous_iff.mpr
  have he : P.inductionSplitCoord ∘ (fun p : R.maximalCompact × S => (p.1 : G) * p.2) =
      fun p => P.splitCoord (P.inducingLevi p.2) :=
    funext fun p => P.inductionSplitCoord_compact_mul_inducing p.1 p.2
  rw [he]
  exact P.continuous_splitCoord.comp (P.continuous_inducingLevi.comp continuous_snd)

theorem inductionSplitCoord_compact (k : R.maximalCompact) :
    P.inductionSplitCoord (k : G) = 0 := by
  simpa only [OneMemClass.coe_one, mul_one, map_one, P.splitCoord_one] using
    P.inductionSplitCoord_compact_mul_inducing k 1

theorem inductionSplitCoord_one : P.inductionSplitCoord 1 = 0 :=
  P.inductionSplitCoord_compact 1

theorem inductionSplitCoord_mul_inducing (g : G) (s : S) :
    P.inductionSplitCoord (g * s) =
      P.inductionSplitCoord g + P.splitCoord (P.inducingLevi s) := by
  obtain ⟨k, r, hr⟩ := P.exists_compact_mul_inducing g
  rw [← hr, mul_assoc]
  change P.inductionSplitCoord ((k : G) * (↑(r * s) : G)) = _
  rw [P.inductionSplitCoord_compact_mul_inducing, P.inductionSplitCoord_compact_mul_inducing,
    map_mul, P.splitCoord_mul]

/-- The weight relating opposite Haar measure to compact probability measure. -/
def oppositeCompactWeight (g : G) : ℝ :=
  Real.exp (-2 * P.rho (P.inductionSplitCoord g))

theorem continuous_oppositeCompactWeight : Continuous P.oppositeCompactWeight :=
  (continuous_const.mul
    (P.rho.continuous_of_finiteDimensional.comp P.continuous_inductionSplitCoord)).rexp

private theorem oppositeCompactWeight_pos (g : G) : 0 < P.oppositeCompactWeight g :=
  Real.exp_pos _

private theorem oppositeCompactWeight_compact (k : R.maximalCompact) :
    P.oppositeCompactWeight (k : G) = 1 := by
  simp only [oppositeCompactWeight, P.inductionSplitCoord_compact, map_zero, mul_zero, Real.exp_zero]

private theorem oppositeCompactWeight_mul_inducing (g : G) (s : S) :
    P.oppositeCompactWeight (g * s) * (modularCharacter s : ℝ) = P.oppositeCompactWeight g := by
  rw [oppositeCompactWeight, P.inductionSplitCoord_mul_inducing, map_add,
    P.modularCharacter_inducingSubgroup, ← Real.exp_add, oppositeCompactWeight]
  congr 1
  ring

local notation "d" => (fun g : G => ENNReal.ofReal (P.oppositeCompactWeight g))

private theorem weight_ne_zero (g : G) : d g ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (P.oppositeCompactWeight_pos g)).ne'

private theorem ofReal_oppositeCompactWeight_mul_inducing (g : G) (s : S) :
    d (g * s) * (modularCharacter s : ℝ≥0∞) = d g := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (P.oppositeCompactWeight_pos _).le,
    P.oppositeCompactWeight_mul_inducing]

private theorem quotient_mk_mul_inducing (g : G) (s : S) : mk (g * s) = mk g := by
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact s.property

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

section QuotientMeasure

local notation "c" => (fun k : R.maximalCompact => mk (k : G))

private theorem continuous_compactCoset : Continuous c :=
  QuotientGroup.continuous_mk.comp continuous_subtype_val

private theorem surjective_compactCoset : Function.Surjective c := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing g
  exact ⟨k, by rw [← hks, P.quotient_mk_mul_inducing]⟩

variable [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)]

private theorem lintegral_weight_mul_compact (hR : R.IsInnerType) (g : G)
    {f : Q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k : R.maximalCompact, d (g * (k : G)) * f (mk (g * (k : G))) ∂R.maximalCompactHaar) =
      ∫⁻ k : R.maximalCompact, f (c k) ∂R.maximalCompactHaar := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have := R.isInvInvariant_maximalCompactHaar
  let μ : Measure G := haar
  have : μ.IsMulRightInvariant := ⟨fun x => by
    rw [map_right_mul_eq_modularCharacterFun_smul μ x]
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one hR x
    rw [h, one_smul]⟩
  let ψ : G → ℝ≥0∞ := fun y => d y⁻¹ * f (mk y⁻¹)
  have hmk : Continuous mk := QuotientGroup.continuous_mk
  have hψ : Measurable ψ :=
    ((P.continuous_oppositeCompactWeight.comp continuous_inv).measurable.ennreal_ofReal).mul
      (hf.comp (hmk.comp continuous_inv).measurable)
  have hcov (s : S) (y : G) :
      ψ (P.inducingSubgroup.subtype s * y) = (modularCharacter s : ℝ≥0∞) * ψ y := by
    have he : (P.inducingSubgroup.subtype s * y)⁻¹ = y⁻¹ * (↑(s⁻¹) : G) := by
      rw [mul_inv_rev, Subgroup.coe_subtype, Subgroup.coe_inv]
    have hd : d (y⁻¹ * (↑(s⁻¹) : G)) = d y⁻¹ * (modularCharacter s : ℝ≥0∞) := by
      simpa only [Subgroup.coe_inv, inv_mul_cancel_right] using
        (P.ofReal_oppositeCompactWeight_mul_inducing (y⁻¹ * (↑(s⁻¹) : G)) s).symm
    simp only [ψ, he, P.quotient_mk_mul_inducing, hd, mul_comm (d y⁻¹), mul_assoc]
  have hSK (y : G) :
      ∃ s : S, ∃ k ∈ R.maximalCompact, P.inducingSubgroup.subtype s * k = y := by
    obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing y⁻¹
    refine ⟨s⁻¹, (k : G)⁻¹, R.maximalCompact.inv_mem k.property, ?_⟩
    rw [Subgroup.coe_subtype, Subgroup.coe_inv, ← mul_inv_rev, hks, inv_inv]
  have hInherited : @BorelSpace R.maximalCompact _ Subtype.instMeasurableSpace :=
    Subtype.borelSpace (fun x : G => x ∈ R.maximalCompact)
  have ht (m : MeasurableSpace R.maximalCompact) (hm : @BorelSpace R.maximalCompact _ m) :
      letI := m
      ∀ κ : Measure R.maximalCompact, κ.IsHaarMeasure →
        (∫⁻ k : R.maximalCompact, ψ ((k : G) * g⁻¹) ∂κ) =
          ∫⁻ k : R.maximalCompact, ψ (k : G) ∂κ := by
    have heq : m = Subtype.instMeasurableSpace :=
      hm.measurable_eq.trans hInherited.measurable_eq.symm
    subst m
    intro κ hκ
    exact CompactFactorization.lintegral_compact_mul_right_of_modular_hom
      P.inducingSubgroup.subtype P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal
      R.maximalCompact R.isMaximalCompact.1 hSK μ κ ψ hψ hcov g⁻¹
  have hi := ht (borel R.maximalCompact) ⟨rfl⟩ R.maximalCompactHaar inferInstance
  have e₁ :
      (∫⁻ k : R.maximalCompact, d (g * (k : G)) * f (mk (g * (k : G))) ∂R.maximalCompactHaar) =
        ∫⁻ k : R.maximalCompact, ψ ((k : G) * g⁻¹) ∂R.maximalCompactHaar := by
    rw [← lintegral_inv_eq_self (μ := R.maximalCompactHaar) (fun k => ψ ((k : G) * g⁻¹))]
    congr 1
    funext k
    simp only [ψ, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  have e₂ : (∫⁻ k : R.maximalCompact, ψ (k : G) ∂R.maximalCompactHaar) =
      ∫⁻ k : R.maximalCompact, f (c k) ∂R.maximalCompactHaar := by
    rw [← lintegral_inv_eq_self (μ := R.maximalCompactHaar) (fun k => f (c k))]
    congr 1
    funext k
    simp only [ψ, ← Subgroup.coe_inv, P.oppositeCompactWeight_compact, ENNReal.ofReal_one, one_mul]
  rw [e₁, hi, e₂]

variable [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  [BorelSpace (P.coverNbar (MonoidHom.id G))]

private theorem measurableEmbedding_oppositeCellMap : MeasurableEmbedding P.oppositeCellMap :=
  P.isOpenEmbedding_oppositeCellMap.measurableEmbedding

private def compactQuotientMeasure : Measure Q :=
  R.maximalCompactHaar.map c

private def oppositeCellMeasure : Measure N :=
  P.compactQuotientMeasure.comap P.oppositeCellMap

private theorem map_oppositeCellMeasure (hR : R.IsInnerType) :
    P.oppositeCellMeasure.map P.oppositeCellMap = P.compactQuotientMeasure := by
  rw [oppositeCellMeasure, P.measurableEmbedding_oppositeCellMap.map_comap]
  apply restrict_eq_self_of_ae_mem
  exact (ae_map_iff P.continuous_compactCoset.measurable.aemeasurable
      P.measurableEmbedding_oppositeCellMap.measurableSet_range).mpr
    (P.ae_compact_mem_range_oppositeCellMap hR)

private theorem measure_univ_oppositeCellMeasure (hR : R.IsInnerType) :
    P.oppositeCellMeasure univ = 1 := by
  calc
    _ = P.oppositeCellMeasure.map P.oppositeCellMap univ := by
      rw [Measure.map_apply P.measurableEmbedding_oppositeCellMap.measurable
        MeasurableSet.univ, preimage_univ]
    _ = 1 := by
      rw [P.map_oppositeCellMeasure hR, compactQuotientMeasure,
        Measure.map_apply P.continuous_compactCoset.measurable MeasurableSet.univ, preimage_univ,
        measure_univ]

/-- Opposite Haar measure in the normalization of compact probability measure. -/
def oppositeHaar : Measure N :=
  P.oppositeCellMeasure.withDensity fun n : N => (d (n : G))⁻¹

omit [MeasurableSpace (G ⧸ P.inducingSubgroup)] [BorelSpace (G ⧸ P.inducingSubgroup)] in
private theorem measurable_weight_oppositeCell : Measurable (fun n : N => d (n : G)) :=
  (P.continuous_oppositeCompactWeight.comp continuous_subtype_val).measurable.ennreal_ofReal

omit [BorelSpace (G ⧸ P.inducingSubgroup)] in
private theorem oppositeHaar_withDensity :
    P.oppositeHaar.withDensity (fun n : N => d (n : G)) = P.oppositeCellMeasure := by
  have he : (fun n : N => (d (n : G))⁻¹) * (fun n : N => d (n : G)) = 1 := by
    funext n
    exact ENNReal.inv_mul_cancel (P.weight_ne_zero n) ENNReal.ofReal_ne_top
  calc
    _ = P.oppositeCellMeasure.withDensity
        ((fun n : N => (d (n : G))⁻¹) * (fun n : N => d (n : G))) :=
      (withDensity_mul _ P.measurable_weight_oppositeCell.inv P.measurable_weight_oppositeCell).symm
    _ = _ := by rw [he, withDensity_one]

private theorem lintegral_extend_oppositeCell (hR : R.IsInnerType) {F : N → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ k : R.maximalCompact,
      Function.extend P.oppositeCellMap F 0 (c k) ∂R.maximalCompactHaar) =
      ∫⁻ n : N, F n ∂P.oppositeCellMeasure := by
  let e := P.measurableEmbedding_oppositeCellMap
  have hzero : Measurable (0 : Q → ℝ≥0∞) := measurable_const
  rw [← lintegral_map (e.measurable_extend hF hzero)
    P.continuous_compactCoset.measurable]
  change (∫⁻ q, Function.extend P.oppositeCellMap F 0 q ∂P.compactQuotientMeasure) = _
  rw [← P.map_oppositeCellMeasure hR, e.lintegral_map]
  simp only [e.injective.extend_apply]

private theorem lintegral_mul_left_oppositeHaar (hR : R.IsInnerType) (n₀ : N)
    {F : N → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ n : N, F (n₀ * n) ∂P.oppositeHaar) = ∫⁻ n : N, F n ∂P.oppositeHaar := by
  let e := P.measurableEmbedding_oppositeCellMap
  let f : Q → ℝ≥0∞ := Function.extend P.oppositeCellMap (fun n : N => (d (n : G))⁻¹ * F n) 0
  have hd := P.measurable_weight_oppositeCell.inv
  have hf : Measurable f := e.measurable_extend (hd.mul hF) measurable_const
  have hl := P.lintegral_weight_mul_compact hR (n₀ : G) hf
  have he₁ : (∫⁻ k : R.maximalCompact,
      d ((n₀ : G) * (k : G)) * f (mk ((n₀ : G) * (k : G))) ∂R.maximalCompactHaar) =
      ∫⁻ k : R.maximalCompact,
        Function.extend P.oppositeCellMap (fun n : N => (d (n : G))⁻¹ * F (n₀ * n)) 0 (c k)
          ∂R.maximalCompactHaar := by
    apply lintegral_congr_ae
    filter_upwards [P.ae_compact_mem_range_oppositeCellMap hR] with k hk
    obtain ⟨n, hn⟩ := hk
    let s : S := ⟨(n : G)⁻¹ * (k : G), QuotientGroup.eq.mp hn⟩
    have hks : (n : G) * s = (k : G) := mul_inv_cancel_left _ _
    have hkn : (n₀ : G) * (k : G) = (↑(n₀ * n) : G) * s := by
      rw [Subgroup.coe_mul, mul_assoc, hks]
    have hmod : (modularCharacter s : ℝ≥0∞) = d (n : G) := by
      have h := P.ofReal_oppositeCompactWeight_mul_inducing (n : G) s
      simpa only [hks, P.oppositeCompactWeight_compact, ENNReal.ofReal_one, one_mul] using h
    have hweight : d ((n₀ : G) * (k : G)) * d (n : G) = d (↑(n₀ * n) : G) := by
      rw [← hmod, hkn, P.ofReal_oppositeCompactWeight_mul_inducing]
    have hratio : d ((n₀ : G) * (k : G)) * (d (↑(n₀ * n) : G))⁻¹ = (d (n : G))⁻¹ := by
      have h := congrArg (fun x : ℝ≥0∞ => (d (n : G))⁻¹ * x * (d (↑(n₀ * n) : G))⁻¹) hweight
      simpa only [mul_left_comm ((d (n : G))⁻¹), ENNReal.inv_mul_cancel
        (P.weight_ne_zero (n : G)) ENNReal.ofReal_ne_top, mul_one, mul_assoc,
        ENNReal.mul_inv_cancel (P.weight_ne_zero (↑(n₀ * n) : G)) ENNReal.ofReal_ne_top] using h
    have hq : mk ((n₀ : G) * (k : G)) = P.oppositeCellMap (n₀ * n) := by
      rw [hkn, P.quotient_mk_mul_inducing]
      rfl
    rw [← hn, hq]
    dsimp only [f]
    rw [e.injective.extend_apply, e.injective.extend_apply, ← mul_assoc, hratio]
  have hL : (∫⁻ k : R.maximalCompact,
      Function.extend P.oppositeCellMap (fun n : N => (d (n : G))⁻¹ * F (n₀ * n)) 0 (c k)
        ∂R.maximalCompactHaar) = ∫⁻ n : N, (d (n : G))⁻¹ * F (n₀ * n) ∂P.oppositeCellMeasure :=
    P.lintegral_extend_oppositeCell hR (hd.mul (hF.comp (measurable_const_mul n₀)))
  rw [he₁, hL] at hl
  have hR' : (∫⁻ k : R.maximalCompact, f (c k) ∂R.maximalCompactHaar) =
      ∫⁻ n : N, (d (n : G))⁻¹ * F n ∂P.oppositeCellMeasure :=
    P.lintegral_extend_oppositeCell hR (hd.mul hF)
  calc
    _ = ∫⁻ n : N, (d (n : G))⁻¹ * F (n₀ * n) ∂P.oppositeCellMeasure :=
      lintegral_withDensity_eq_lintegral_mul _ hd (hF.comp (measurable_const_mul n₀))
    _ = ∫⁻ k : R.maximalCompact, f (c k) ∂R.maximalCompactHaar := hl
    _ = ∫⁻ n : N, (d (n : G))⁻¹ * F n ∂P.oppositeCellMeasure := hR'
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hd hF).symm

/-- The compact normalization defines a left Haar measure on the opposite radical. -/
theorem isHaarMeasure_oppositeHaar (hR : R.IsInnerType) : P.oppositeHaar.IsHaarMeasure := by
  let := R.t2Space
  let η := P.oppositeCellMeasure
  have hη : IsProbabilityMeasure η := ⟨P.measure_univ_oppositeCellMeasure hR⟩
  refine { lt_top_of_isCompact := ?_, map_mul_left_eq_self := ?_, open_pos := ?_ }
  · intro C hC
    have hInv : Continuous (fun n : N => (P.oppositeCompactWeight (n : G))⁻¹) :=
      (P.continuous_oppositeCompactWeight.comp continuous_subtype_val).inv₀
        (fun n => (P.oppositeCompactWeight_pos n).ne')
    obtain ⟨b, hb⟩ := hC.bddAbove_image hInv.continuousOn
    rw [oppositeHaar, withDensity_apply _ hC.measurableSet]
    calc
      _ ≤ ∫⁻ _ : N in C, ENNReal.ofReal b ∂η := by
        apply setLIntegral_mono' hC.measurableSet
        intro n hn
        rw [← ENNReal.ofReal_inv_of_pos (P.oppositeCompactWeight_pos n)]
        exact ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem _ hn))
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top η C)
  · intro n₀
    ext1 C hC
    rw [Measure.map_apply (measurable_const_mul n₀) hC]
    have hI : Measurable (C.indicator (1 : N → ℝ≥0∞)) := measurable_const.indicator hC
    have he : C.indicator (1 : N → ℝ≥0∞) ∘ (n₀ * ·) =
        ((n₀ * ·) ⁻¹' C).indicator 1 := rfl
    have h := P.lintegral_mul_left_oppositeHaar hR n₀ hI
    change (∫⁻ n, (C.indicator 1 ∘ (n₀ * ·)) n ∂P.oppositeHaar) = _ at h
    rw [he, lintegral_indicator_one (measurable_const_mul n₀ hC), lintegral_indicator_one hC] at h
    exact h
  · intro U hU hne hzero
    have hac : P.oppositeCellMeasure ≪ P.oppositeHaar := by
      rw [← P.oppositeHaar_withDensity]
      exact withDensity_absolutelyContinuous _ _
    have hηzero := hac hzero
    have e := P.measurableEmbedding_oppositeCellMap
    have hO : IsOpen (P.oppositeCellMap '' U) := P.isOpenEmbedding_oppositeCellMap.isOpenMap U hU
    rw [oppositeCellMeasure, e.comap_apply, compactQuotientMeasure,
      Measure.map_apply P.continuous_compactCoset.measurable hO.measurableSet] at hηzero
    apply (hO.preimage P.continuous_compactCoset).measure_ne_zero R.maximalCompactHaar _ hηzero
    obtain ⟨n, hn⟩ := hne
    obtain ⟨k, hk⟩ := P.surjective_compactCoset (P.oppositeCellMap n)
    exact ⟨k, show c k ∈ P.oppositeCellMap '' U by rw [hk]; exact mem_image_of_mem _ hn⟩

theorem integral_oppositeCompactWeight (hR : R.IsInnerType) :
    (∫ n : N, P.oppositeCompactWeight (n : G) ∂P.oppositeHaar) = 1 := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := P.oppositeHaar)
    P.measurable_weight_oppositeCell
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ : N => (1 : ℝ))
  rw [P.oppositeHaar_withDensity, integral_const, Measure.real,
    P.measure_univ_oppositeCellMeasure hR, ENNReal.toReal_one, one_smul] at h
  simpa only [Pi.one_apply, ENNReal.toReal_ofReal (P.oppositeCompactWeight_pos _).le, smul_eq_mul,
    mul_one] using h.symm

/-- Transfer an integral on the opposite cell from compact to opposite Haar. -/
theorem integral_extend_oppositeCell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (hR : R.IsInnerType) {F : N → V}
    (hF : Measurable F) :
    (∫ k : R.maximalCompact, Function.extend P.oppositeCellMap F 0 (c k) ∂R.maximalCompactHaar) =
      ∫ n : N, P.oppositeCompactWeight (n : G) • F n ∂P.oppositeHaar := by
  let e := P.measurableEmbedding_oppositeCellMap
  have hzero : Measurable (0 : Q → V) := measurable_const
  rw [← integral_map P.continuous_compactCoset.measurable.aemeasurable
    (e.measurable_extend hF hzero).aestronglyMeasurable]
  change (∫ q, Function.extend P.oppositeCellMap F 0 q ∂P.compactQuotientMeasure) = _
  rw [← P.map_oppositeCellMeasure hR, e.integral_map]
  simp only [e.injective.extend_apply]
  rw [← P.oppositeHaar_withDensity,
    integral_withDensity_eq_integral_toReal_smul P.measurable_weight_oppositeCell
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext n
  rw [ENNReal.toReal_ofReal (P.oppositeCompactWeight_pos _).le]

end QuotientMeasure

end Langlands.RealReductive.ParabolicPair
