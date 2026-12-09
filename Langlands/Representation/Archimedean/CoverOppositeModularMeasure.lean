import Langlands.Representation.Archimedean.CoverOppositeChartMeasure
import Langlands.Representation.Archimedean.ModularCompactQuotientMeasure

/-!
# Modular density on the opposite logarithmic chart

The inverse subgroup modular factor reweights compact quotient measure on the
opposite logarithmic chart. Split conjugation scales this measure by the ratio
of the ambient and parabolic modular characters at the inverse split element.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Langlands.Archimedean Langlands.HarishChandraSchwartz
open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "H" => P.coverContractingParabolic p
local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "Q" => P.CoverCompactQuotient p
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "q" => fun g : E => (QuotientGroup.mk (P.coverCompactCoordinate p hp hP g) : Q)
local notation "chart" => P.coverOppositeCompactCoordinate p hp hP
local notation "e" => P.coverCompactQuotientHomeomorph p hp hP

omit [IsTopologicalGroup E] in
include hp in
theorem isClosed_coverContractingParabolic : IsClosed (H : Set E) :=
  P.isClosed_parabolicUnits.preimage (R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous)

include hp hP in
theorem isIwasawaPair_coverContractingParabolic : IsIwasawaPair H K := by
  intro g
  obtain ⟨k, X, u, hg⟩ := P.exists_coverKAN p hp hP g⁻¹
  have hu : P.coverA p X * (u : E) ∈ H :=
    (H).mul_mem (P.coverA_mem_coverContractingParabolic p hp X)
      (P.coverN_le_coverContractingParabolic p hp u.property)
  refine ⟨_, (H).inv_mem hu, (k⁻¹ : K), (k⁻¹).property, ?_⟩
  simpa only [inv_inv, mul_inv_rev, mul_assoc, Subgroup.coe_inv] using congrArg Inv.inv hg

private theorem compactCoset_eq_iff (g g' : E) :
    q g = q g' ↔ (QuotientGroup.mk g : E ⧸ H) = QuotientGroup.mk g' := by
  rw [← (e).injective.eq_iff]
  exact iff_of_eq (congrArg₂ Eq
    (P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g)
    (P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g'))

variable [LocallyCompactSpace (P.coverContractingParabolic p)]

local notation "w" => iwasawaModularFactor (P.isIwasawaPair_coverContractingParabolic p hp hP)

/-- Inverse parabolic modular factor at the inverse lifted opposite exponential. -/
def coverOppositeChartDensity (Y : W) : ℝ≥0∞ :=
  (w (n Y)⁻¹)⁻¹

local notation "d" => P.coverOppositeChartDensity p hp hP

theorem continuous_coverOppositeChartDensity : Continuous d := by
  have hK : IsCompact (K : Set E) := hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  exact ((continuous_iwasawaModularFactor _ (P.isClosed_coverContractingParabolic p hp) hK).comp
    ((R.continuous_coverExp p hp).comp continuous_subtype_val).inv).fun_inv

private theorem iwasawaModularFactor_ne_zero_top (g : E) : w g ≠ 0 ∧ w g ≠ ⊤ := by
  have hK : IsCompact (K : Set E) := hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  obtain ⟨h, hh, k, hk, rfl⟩ := P.isIwasawaPair_coverContractingParabolic p hp hP g
  rw [iwasawaModularFactor_mul _ (P.isClosed_coverContractingParabolic p hp) hK
    (⟨h, hh⟩ : H) (⟨k, hk⟩ : K)]
  exact ⟨by exact_mod_cast (modularCharacterFun_pos (⟨h, hh⟩ : H)).ne', ENNReal.coe_ne_top⟩

theorem coverOppositeChartDensity_ne_zero (Y : W) : d Y ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (P.iwasawaModularFactor_ne_zero_top p hp hP (n Y)⁻¹).2

theorem coverOppositeChartDensity_ne_top (Y : W) : d Y ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (P.iwasawaModularFactor_ne_zero_top p hp hP (n Y)⁻¹).1

/-- The regular lifted split exponential regarded as a parabolic element. -/
def coverRegularSplit (s : ℝ) : H :=
  ⟨P.coverA p (s • P.regularElement), P.coverA_mem_coverContractingParabolic p hp _⟩

local notation "liftSplit" => P.coverRegularSplit p hp

omit [LocallyCompactSpace (P.coverContractingParabolic p)] in
private theorem compactCoset_dilation_iff (s : ℝ) (Y : W) (g : E) :
    chart (P.oppositeDilation s Y) = q ((liftSplit s : E) * g) ↔ chart Y = q g := by
  change q (n (P.oppositeDilation s Y)) = _ ↔ q (n Y) = _
  rw [P.compactCoset_eq_iff p hp hP, P.compactCoset_eq_iff p hp hP]
  dsimp only
  rw [P.coverExp_oppositeDilation p hp s Y]
  change (QuotientGroup.mk ((liftSplit s : E) * n Y * (liftSplit s : E)⁻¹) : E ⧸ H) =
    QuotientGroup.mk ((liftSplit s : E) * g) ↔ _
  rw [QuotientGroup.mk_mul_of_mem _ ((H).inv_mem (liftSplit s).property),
    QuotientGroup.mk_mul_left_cancel_iff]

private theorem coverOppositeChartDensity_dilation (s : ℝ) (Y : W) (k : K)
    (hk : chart Y = q (k : E)) :
    w ((k : E)⁻¹ * (liftSplit s : E)⁻¹) * d (P.oppositeDilation s Y) =
      (modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞) * d Y := by
  have hH := P.isClosed_coverContractingParabolic p hp
  have hK : IsCompact (K : Set E) := hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  have hmem : (k : E)⁻¹ * n Y ∈ H := by
    rw [coverOppositeCompactCoordinate, P.compactCoset_eq_iff p hp hP] at hk
    exact QuotientGroup.eq.mp hk.symm
  let h : H := ⟨(k : E)⁻¹ * n Y, hmem⟩
  have hn : n Y = (k : E) * (h : E) := by
    change n Y = (k : E) * ((k : E)⁻¹ * n Y)
    rw [mul_inv_cancel_left]
  have hw : w (n Y)⁻¹ = (modularCharacter h⁻¹ : ℝ≥0∞) := by
    rw [hn, mul_inv_rev]
    exact iwasawaModularFactor_mul _ hH hK h⁻¹ k⁻¹
  let b := (k : E)⁻¹ * (liftSplit s : E)⁻¹
  have hnd : (n (P.oppositeDilation s Y))⁻¹ = ((liftSplit s * h⁻¹ : H) : E) * b := by
    dsimp only at hn ⊢
    rw [P.coverExp_oppositeDilation p hp s Y, hn]
    simp only [b, coverRegularSplit, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev,
      inv_inv, mul_assoc]
  have hwd : w (n (P.oppositeDilation s Y))⁻¹ =
      (modularCharacter (liftSplit s) : ℝ≥0∞) * (w (n Y)⁻¹ * w b) := by
    rw [hnd, iwasawaModularFactor_mul_left _ hH hK, map_mul, ENNReal.coe_mul, hw, mul_assoc]
  have ha0 : (modularCharacter (liftSplit s) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (modularCharacterFun_pos (liftSplit s)).ne'
  have hwb := P.iwasawaModularFactor_ne_zero_top p hp hP b
  have hwn := P.iwasawaModularFactor_ne_zero_top p hp hP (n Y)⁻¹
  have ha_inv : (modularCharacter (liftSplit s) : ℝ≥0∞)⁻¹ = (modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞) := by
    have hmul :
        (modularCharacter (liftSplit s) : ℝ≥0∞) * (modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, ENNReal.coe_one]
    apply (ENNReal.mul_right_inj ha0 ENNReal.coe_ne_top).mp
    rw [ENNReal.mul_inv_cancel ha0 ENNReal.coe_ne_top, hmul]
  change w b * (w (n (P.oppositeDilation s Y))⁻¹)⁻¹ =
    (modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞) * (w (n Y)⁻¹)⁻¹
  rw [hwd, ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.coe_ne_top),
    ENNReal.mul_inv (Or.inl hwn.1) (Or.inl hwn.2), ha_inv]
  calc
    _ = (w b * (w b)⁻¹) * ((modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞) * (w (n Y)⁻¹)⁻¹) := by
      ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hwb.1 hwb.2, one_mul]

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure (R.coverMaximalCompact p))

/-- The compact quotient measure on the opposite chart with inverse modular density. -/
def coverOppositeModularMeasure : Measure W :=
  (P.coverOppositeChartMeasure p hp hP μ).withDensity d

local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ

omit [LocallyCompactSpace (P.coverContractingParabolic p)] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
private theorem lintegral_extend_oppositeChart {F : W → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k : K, extend chart F 0 (q (k : E)) ∂μ) =
      ∫⁻ Y : W, F Y ∂(P.coverOppositeChartMeasure p hp hP μ) := by
  let ν := P.coverOppositeChartMeasure p hp hP μ
  let mk : K → Q := QuotientGroup.mk
  have hc := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).measurableEmbedding
  have hm : Measurable (extend chart F 0) := hc.measurable_extend hF measurable_const
  have hext : (range chart).indicator (extend chart F 0) = extend chart F 0 := by
    funext u
    by_cases hu : u ∈ range chart
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu, Function.extend_apply' _ _ _ hu]
      rfl
  simp only [P.coverCompactCoordinate_compact p hp hP]
  change (∫⁻ k, extend chart F 0 (mk k) ∂μ) = ∫⁻ Y, F Y ∂ν
  rw [← lintegral_map hm QuotientGroup.continuous_mk.measurable, ← hext,
    lintegral_indicator hc.measurableSet_range, ← P.map_coverOppositeChartMeasure p hp hP μ,
    lintegral_map hm hc.measurable]
  exact lintegral_congr (hc.injective.extend_apply F 0)

omit [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace P.oppositePair.nilradicalLieSpace] in
private theorem lintegral_compactCoset_mul [IsHaarMeasure μ]
    {F : Q → ℝ≥0∞} (hF : Measurable F) (a : E) :
    (∫⁻ k : K, w ((k : E)⁻¹ * a⁻¹) * F (q (a * k)) ∂μ) =
      (modularCharacter a⁻¹ : ℝ≥0∞) * (∫⁻ k : K, F (q (k : E)) ∂μ) := by
  have hH := P.isClosed_coverContractingParabolic p hp
  have hK : IsCompact (K : Set E) := hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : LocallyCompactSpace K := inferInstance
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set E))
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set E))
  have hδK (k : K) : (modularCharacter k : ℝ≥0∞) = 1 := by
    rw [modularCharacter_eq_one_of_mem_compact_intersection hK.isClosed hK k k.property,
      ENNReal.coe_one]
  have : IsInvInvariant μ := ⟨by
    rw [(Langlands.Haar.haarInversionDensity K μ).1,
      show (fun k : K => (modularCharacter k : ℝ≥0∞)) = 1 from funext hδK, withDensity_one]⟩
  let φ : E → ℝ≥0∞ := fun g => w g * F (q g⁻¹)
  have hq : Measurable q :=
    QuotientGroup.continuous_mk.measurable.comp (P.continuous_coverCompactCoordinate p hp hP).measurable
  have hφ : Measurable φ := (continuous_iwasawaModularFactor _ hH hK).measurable.mul
    (hF.comp (hq.comp measurable_inv))
  have hcov (h : H) (g : E) :
      φ ((h : E) * g) = (modularCharacter h : ℝ≥0∞) * φ g := by
    have heq : q (((h : E) * g)⁻¹) = q g⁻¹ := by
      rw [P.compactCoset_eq_iff p hp hP, mul_inv_rev]
      exact QuotientGroup.mk_mul_of_mem _ ((H).inv_mem h.property)
    simp only [φ, heq, iwasawaModularFactor_mul_left _ hH hK, mul_assoc]
  have hφK (k : K) : φ ((k : E)⁻¹) = F (q (k : E)) := by
    have hw : w ((k : E)⁻¹) = 1 := by
      simpa only [Subgroup.coe_one, one_mul, Subgroup.coe_inv, map_one, ENNReal.coe_one] using
        iwasawaModularFactor_mul _ hH hK (1 : H) k⁻¹
    simp only [φ, hw, inv_inv, one_mul]
  have hi := lintegral_compact_mul_right_of_modularCovariance
    (P.isIwasawaPair_coverContractingParabolic p hp hP) hH hK μ hφ hcov a⁻¹
  rw [← lintegral_inv_eq_self (μ := μ) (fun k : K => φ ((k : E) * a⁻¹)),
    ← lintegral_inv_eq_self (μ := μ) (fun k : K => φ (k : E))] at hi
  simp only [Subgroup.coe_inv, hφK] at hi
  simpa only [φ, mul_inv_rev, inv_inv] using hi

/-- Split conjugation scales the reweighted opposite chart measure by the quotient
of ambient and subgroup modular characters. -/
theorem map_oppositeDilation_coverOppositeModularMeasure [IsHaarMeasure μ] (s : ℝ) :
    Measure.map (P.oppositeDilation s) Λ =
      ((modularCharacter (liftSplit s : E)⁻¹ : ℝ≥0∞) / (modularCharacter (liftSplit s)⁻¹ : ℝ≥0∞)) • Λ := by
  let D := P.oppositeDilation s
  have hD : Measurable D := D.toLinearMap.continuous_of_finiteDimensional.measurable
  have hd : Measurable d := (P.continuous_coverOppositeChartDensity p hp hP).measurable
  apply Measure.ext_of_lintegral
  intro f hf
  let F : W → ℝ≥0∞ := fun Y => d Y * f Y
  let F' : W → ℝ≥0∞ := fun Y => d Y * f (D Y)
  let c : ℝ≥0∞ := modularCharacter (liftSplit s)⁻¹
  let cG : ℝ≥0∞ := modularCharacter (liftSplit s : E)⁻¹
  have hF : Measurable F := hd.mul hf
  have hF' : Measurable F' := hd.mul (hf.comp hD)
  have hc := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).measurableEmbedding
  have hExt : Measurable (extend chart F 0) := hc.measurable_extend hF measurable_const
  have hi := P.lintegral_compactCoset_mul p hp hP μ hExt (liftSplit s : E)
  have hpoint (k : K) :
      w ((k : E)⁻¹ * (liftSplit s : E)⁻¹) * extend chart F 0 (q ((liftSplit s : E) * k)) =
        c * extend chart F' 0 (q (k : E)) := by
    by_cases hk : q (k : E) ∈ range chart
    · obtain ⟨Y, hY⟩ := hk
      rw [← hY, ← (P.compactCoset_dilation_iff p hp hP s Y k).mpr hY,
        hc.injective.extend_apply, hc.injective.extend_apply]
      change w ((k : E)⁻¹ * (liftSplit s : E)⁻¹) * (d (D Y) * f (D Y)) =
        c * (d Y * f (D Y))
      rw [← mul_assoc, P.coverOppositeChartDensity_dilation p hp hP s Y k hY, mul_assoc]
    · have hnot : q ((liftSplit s : E) * k) ∉ range chart := by
        rintro ⟨Z, hZ⟩
        obtain ⟨Y, rfl⟩ := D.surjective Z
        exact hk ⟨Y, (P.compactCoset_dilation_iff p hp hP s Y k).mp hZ⟩
      rw [Function.extend_apply' _ _ _ hnot, Function.extend_apply' _ _ _ hk]
      simp
  simp_rw [hpoint] at hi
  have hmeas : Measurable (fun k : K => extend chart F' 0 (q (k : E))) :=
    (hc.measurable_extend hF' measurable_const).comp
      (QuotientGroup.continuous_mk.measurable.comp
        ((P.continuous_coverCompactCoordinate p hp hP).comp continuous_subtype_val).measurable)
  have hc0 : c ≠ 0 := ENNReal.coe_ne_zero.mpr (modularCharacterFun_pos (liftSplit s)⁻¹).ne'
  have hct : c ≠ ⊤ := ENNReal.coe_ne_top
  rw [lintegral_const_mul c hmeas, P.lintegral_extend_oppositeChart p hp hP μ hF',
    P.lintegral_extend_oppositeChart p hp hP μ hF] at hi
  rw [lintegral_map hf hD, lintegral_smul_measure]
  unfold coverOppositeModularMeasure
  have hfD : Measurable (fun Y => f (D Y)) := hf.comp hD
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hfD, lintegral_withDensity_eq_lintegral_mul _ hd hf]
  change (∫⁻ Y, F' Y ∂_) = (cG / c) * (∫⁻ Y, F Y ∂_)
  apply (ENNReal.mul_right_inj hc0 hct).mp
  rw [← mul_assoc, ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  exact hi

end Langlands.RealReductive.ParabolicPair
