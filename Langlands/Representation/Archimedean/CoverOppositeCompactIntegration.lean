import Langlands.Representation.Archimedean.CoverOppositeChartMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact integration above the opposite cell

The opposite logarithmic chart lifts to a product with the compact Levi.
Compact integration restricted to this open set uses the product of the
opposite chart measure and normalized Haar measure of the compact Levi.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean MeasureTheory Set Topology
open scoped ENNReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "M" => Subgroup.comap (Subgroup.subtype (R.coverMaximalCompact p)) (P.coverM p)
local notation "Q" => P.CoverCompactQuotient p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "χ" => P.coverOppositeCompactCoordinate p hp hP
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "mk" => (QuotientGroup.mk : K → Q)
local notation "Ω" => mk ⁻¹' range χ

/-- Multiply the compact factor of the lifted opposite exponential by a
compact Levi element on the right. -/
def coverOppositeCompactProduct (z : W × M) : K :=
  κ (R.coverExp p (z.1 : R.lieAlgebra)) * z.2

local notation "Φ" => P.coverOppositeCompactProduct p hp hP

theorem continuous_coverOppositeCompactProduct : Continuous Φ :=
  ((P.continuous_coverCompactCoordinate p hp hP).comp
    ((R.continuous_coverExp p hp).comp (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)

theorem mk_coverOppositeCompactProduct (Y : W) (m : M) : mk (Φ (Y, m)) = χ Y :=
  QuotientGroup.mk_mul_of_mem _ m.property

theorem range_coverOppositeCompactProduct : range Φ = Ω := by
  ext k
  constructor
  · rintro ⟨⟨Y, m⟩, rfl⟩
    exact ⟨Y, (P.mk_coverOppositeCompactProduct p hp hP Y m).symm⟩
  · rintro ⟨Y, hY⟩
    let c := κ (R.coverExp p (Y : R.lieAlgebra))
    have hmem : c⁻¹ * k ∈ M := QuotientGroup.eq.mp hY
    exact ⟨(Y, ⟨c⁻¹ * k, hmem⟩), mul_inv_cancel_left c k⟩

theorem isOpenEmbedding_coverOppositeCompactProduct : IsOpenEmbedding Φ := by
  let e := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).toIsEmbedding.toHomeomorph
  let q (k : Ω) : range χ := ⟨mk k, k.property⟩
  let y (k : Ω) : W := e.symm (q k)
  let c (Y : W) := κ (R.coverExp p (Y : R.lieAlgebra))
  have hy (k : Ω) : χ (y k) = mk k :=
    congrArg Subtype.val (e.apply_symm_apply (q k))
  have hc : Continuous c := (P.continuous_coverCompactCoordinate p hp hP).comp
    ((R.continuous_coverExp p hp).comp continuous_subtype_val)
  have hcy : Continuous y := e.symm.continuous.comp
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  let F (z : W × M) : Ω := ⟨Φ z, (P.range_coverOppositeCompactProduct p hp hP) ▸
    mem_range_self z⟩
  let L (k : Ω) : W × M :=
    ⟨y k, ⟨(c (y k))⁻¹ * (k : K), QuotientGroup.eq.mp (hy k)⟩⟩
  let Ψ : W × M ≃ₜ Ω :=
    { toFun := F
      invFun := L
      left_inv := fun ⟨Y, m⟩ => by
        have hY : y (F (Y, m)) = Y := by
          apply (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).injective
          rw [hy]
          exact P.mk_coverOppositeCompactProduct p hp hP Y m
        refine Prod.ext hY (Subtype.ext ?_)
        change (c (y (F (Y, m))))⁻¹ * (c Y * (m : K)) = m
        rw [hY, inv_mul_cancel_left]
      right_inv := fun k => Subtype.ext (mul_inv_cancel_left (c (y k)) (k : K))
      continuous_toFun := (P.continuous_coverOppositeCompactProduct p hp hP).subtype_mk _
      continuous_invFun := hcy.prodMk (((hc.comp hcy).inv.mul continuous_subtype_val).subtype_mk _) }
  have hΩ : IsOpen Ω :=
    (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).isOpen_range.preimage
      QuotientGroup.continuous_mk
  exact hΩ.isOpenEmbedding_subtypeVal.comp Ψ.isOpenEmbedding

variable [SecondCountableTopology E]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure μ] [Measure.IsMulRightInvariant μ]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]

local notation "ν" => P.coverOppositeChartMeasure p hp hP μ

/-- Above the open opposite chart the compact measure is the product of its
quotient measure in logarithmic coordinates and probability Haar on each fiber. -/
theorem measurePreserving_coverOppositeCompactProduct :
    MeasurePreserving Φ (Measure.prod ν η) (μ.restrict Ω) := by
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set E))
  let : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (M : Set K))
  have hχ := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).measurableEmbedding
  have hΩ : MeasurableSet Ω := QuotientGroup.continuous_mk.measurable hχ.measurableSet_range
  have hΦ := (P.continuous_coverOppositeCompactProduct p hp hP).measurable
  refine ⟨hΦ, ?_⟩
  have hInt (f : K → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z, f (Φ z) ∂(Measure.prod ν η)) = ∫⁻ k, Set.indicator Ω f k ∂μ := by
    let g : K → ℝ≥0∞ := Set.indicator Ω f
    let H (Y : W) := ∫⁻ m : M, f (Φ (Y, m)) ∂η
    let J : Q → ℝ≥0∞ := Function.extend χ H 0
    have hH : Measurable H := (hf.comp hΦ).lintegral_prod_right'
    have hJ : Measurable J := hχ.measurable_extend hH measurable_const
    have hmap : (∫⁻ Y, H Y ∂ν) = ∫⁻ k : K, J (mk k) ∂μ := by
      have hJχ : (fun Y => J (χ Y)) = H := funext (hχ.injective.extend_apply H 0)
      have hind : (range χ).indicator J = J := by
        funext q
        by_cases hq : q ∈ range χ
        · exact indicator_of_mem hq _
        · rw [indicator_of_notMem hq]
          change 0 = Function.extend χ H 0 q
          rw [Function.extend_apply' _ _ _ hq]
          rfl
      rw [← hJχ, ← lintegral_map hJ hχ.measurable,
        P.map_coverOppositeChartMeasure p hp hP μ, ← lintegral_indicator hχ.measurableSet_range,
        hind, lintegral_map hJ QuotientGroup.continuous_mk.measurable]
    have hfiber (k : K) : J (mk k) = ∫⁻ m : M, g (k * (m : K)) ∂η := by
      by_cases hk : k ∈ Ω
      · obtain ⟨⟨Y, m₀⟩, rfl⟩ := (P.range_coverOppositeCompactProduct p hp hP).symm ▸ hk
        rw [P.mk_coverOppositeCompactProduct p hp hP Y m₀]
        change Function.extend χ H 0 (χ Y) = _
        rw [hχ.injective.extend_apply]
        have he (m : M) : Φ (Y, m₀) * (m : K) = Φ (Y, m₀ * m) := by
          simp only [coverOppositeCompactProduct, Subgroup.coe_mul, mul_assoc]
        simp only [he]
        rw [lintegral_mul_left_eq_self (fun m : M => g (Φ (Y, m))) m₀]
        apply lintegral_congr
        intro m
        have hm : Φ (Y, m) ∈ Ω :=
          (P.range_coverOppositeCompactProduct p hp hP) ▸ mem_range_self (Y, m)
        exact (indicator_of_mem hm f).symm
      · have hk' : mk k ∉ range χ := hk
        change Function.extend χ H 0 (mk k) = _
        rw [Function.extend_apply' _ _ _ hk']
        have hzero (m : M) : g (k * (m : K)) = 0 := by
          apply indicator_of_notMem
          simpa only [mem_preimage, QuotientGroup.mk_mul_of_mem k m.property] using hk
        simp only [hzero, lintegral_zero, Pi.zero_apply]
    have hg : Measurable (Function.uncurry (fun (k : K) (m : M) => g (k * (m : K)))) :=
      (hf.indicator hΩ).comp (measurable_fst.mul (continuous_subtype_val.measurable.comp measurable_snd))
    calc
      _ = ∫⁻ Y, H Y ∂ν := lintegral_prod _ (hf.comp hΦ).aemeasurable
      _ = ∫⁻ k : K, J (mk k) ∂μ := hmap
      _ = ∫⁻ k : K, ∫⁻ m : M, g (k * (m : K)) ∂η ∂μ := lintegral_congr hfiber
      _ = ∫⁻ m : M, ∫⁻ k : K, g (k * (m : K)) ∂μ ∂η :=
        lintegral_lintegral_swap hg.aemeasurable
      _ = ∫⁻ k, g k ∂μ := by
        simp only [lintegral_mul_right_eq_self (μ := μ) g, lintegral_const, measure_univ, mul_one]
  ext S hS
  have h := hInt (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
  rw [← lintegral_map (measurable_const.indicator hS) hΦ,
    lintegral_indicator_const hS, lintegral_indicator hΩ, lintegral_indicator_const hS,
    one_mul, one_mul] at h
  exact h

/-- Integrate a vector-valued function vanishing off the lifted opposite cell
by averaging over the compact Levi and then integrating in logarithmic coordinates. -/
theorem integral_coverOppositeCompactProduct {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : K → V) (hF : Integrable F μ) (hs : ∀ k ∉ Ω, F k = 0) :
    (∫ k, F k ∂μ) = ∫ Y, ∫ m, F (Φ (Y, m)) ∂η ∂ν := by
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set E))
  let : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (M : Set K))
  have he := (P.isOpenEmbedding_coverOppositeCompactProduct p hp hP).measurableEmbedding
  have hm := P.measurePreserving_coverOppositeCompactProduct p hp hP μ η
  have hi := hm.integrable_comp_of_integrable hF.integrableOn
  have hΩ : MeasurableSet Ω := by
    rw [← P.range_coverOppositeCompactProduct p hp hP]
    exact he.measurableSet_range
  have hind : Set.indicator Ω F = F :=
    Set.indicator_eq_self.2 fun k hk => by_contra fun h => hk (hs k h)
  calc
    _ = ∫ k, Set.indicator Ω F k ∂μ := by rw [hind]
    _ = ∫ k in Ω, F k ∂μ := integral_indicator hΩ
    _ = ∫ z, F (Φ z) ∂(Measure.prod ν η) := (hm.integral_comp he F).symm
    _ = _ := integral_prod (F ∘ Φ) hi

end Langlands.RealReductive.ParabolicPair
