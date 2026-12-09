import Langlands.Representation.Archimedean.CoverLocalizedCompactSections
import Langlands.Representation.Archimedean.CoverOppositeCompactIntegration
import Langlands.Representation.Archimedean.CoverOppositeSplitTranslate
import Langlands.Representation.Archimedean.CoverOppositeWeightSupport

/-!
# Compact matrix coefficients of opposite-cell translates

For a minimal parabolic pair on a finite central cover, the matrix coefficient
of a split translate of a localized section is an integral in opposite
logarithmic coordinates. Right Levi covariance and unitarity remove the
compact Levi variable from the product-chart integration formula.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean MeasureTheory Set

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "M" => Subgroup.comap (Subgroup.subtype (R.coverMaximalCompact p)) (P.coverM p)
local notation "H" => P.coverContractingParabolic p
local notation "Q" => P.CoverCompactQuotient p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "χ" => P.coverOppositeCompactCoordinate p hp hP
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "X" => P.coverSplitCoordinate p hp hP
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)
local notation "c" => fun Y : W => κ (n Y)
local notation "mk" => (QuotientGroup.mk : K → Q)
local notation "Φ" => P.coverOppositeCompactProduct p hp hP
local notation "Ω" => mk ⁻¹' range χ

/-- Inverse split translation of compact representatives preserves the
opposite cell of the compact quotient. -/
theorem coverCompactCoordinate_inv_split_mem_oppositeCell_iff (s : ℝ) (k : K) :
    mk (κ ((a s)⁻¹ * (k : E))) ∈ range χ ↔ k ∈ Ω := by
  have hq (g g' : E) :
      mk (κ g) = mk (κ g') ↔ (QuotientGroup.mk g : E ⧸ H) = QuotientGroup.mk g' := by
    rw [← (P.coverCompactQuotientHomeomorph p hp hP).injective.eq_iff]
    exact iff_of_eq (congrArg₂ Eq
      (P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g)
      (P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g'))
  have he (Y : W) : χ (P.oppositeDilation s Y) = mk k ↔
      χ Y = mk (κ ((a s)⁻¹ * (k : E))) := by
    rw [← congrArg mk (P.coverCompactCoordinate_compact p hp hP k)]
    change mk (κ (n (P.oppositeDilation s Y))) = mk (κ (k : E)) ↔
      mk (κ (n Y)) = mk (κ ((a s)⁻¹ * (k : E)))
    rw [hq, hq]
    have hD : n (P.oppositeDilation s Y) = a s * n Y * (a s)⁻¹ :=
      P.coverExp_oppositeDilation p hp s Y
    rw [hD, QuotientGroup.mk_mul_of_mem _ ((H).inv_mem
      (P.coverA_mem_coverContractingParabolic p hp _))]
    have hcancel : (QuotientGroup.mk (a s * n Y) : E ⧸ H) =
        QuotientGroup.mk (a s * ((a s)⁻¹ * (k : E))) ↔
        (QuotientGroup.mk (n Y) : E ⧸ H) = QuotientGroup.mk ((a s)⁻¹ * (k : E)) :=
      QuotientGroup.mk_mul_left_cancel_iff
    simpa only [mul_inv_cancel_left] using hcancel
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨P.oppositeDilation s Y, (he Y).mpr hY⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨Z, rfl⟩ := (P.oppositeDilation s).surjective Y
    exact ⟨Z, (he Z).mp hY⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}

include hp in
private theorem inducedSmooth_apply_mul_coverM (F : P.inducedSmooth p σ ν) (g : E)
    (m : P.coverM p) : F.val (g * (m : E)) = σ m⁻¹ (F.val g) := by
  simpa only [P.coverA_zero p hp, Subgroup.coe_one, mul_one, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul] using F.property.2 g m 0 1

variable [MeasurableSpace (R.coverMaximalCompact p)] (μ : Measure (R.coverMaximalCompact p))

/-- Pair the compact restriction of a split translate with a compact test
section, taking the Hermitian product linear in the translated section. -/
def coverSplitMatrixCoefficient (F : P.inducedSmooth p σ ν) (v : C(K, V)) (s : ℝ) : ℂ :=
  ∫ k : K, inner ℂ (v k) (F.val ((a s)⁻¹ * (k : E))) ∂μ

variable [SecondCountableTopology E] [BorelSpace (R.coverMaximalCompact p)] [IsFiniteMeasure μ]
  [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]

local notation "λchart" => P.coverOppositeChartMeasure p hp hP μ
local notation "ℓ" => P.normalizedSplitParameter ν
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP

variable (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)
  (F : P.inducedSmooth p σ ν) (v : C(R.coverMaximalCompact p, V))
  (hv : ∀ (k : R.coverMaximalCompact p) (m : P.coverM p),
    v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
      σ m⁻¹ (v k))

include η hσ hv in
/-- The compact matrix coefficient of a section vanishing off the lifted
opposite cell in the compact picture is an opposite-coordinate integral. -/
theorem coverSplitMatrixCoefficient_eq_integral_opposite (s : ℝ)
    (hF : ∀ k ∉ Ω, F.val (k : E) = 0) :
    P.coverSplitMatrixCoefficient p μ F v s = ∫ Z : W,
      Complex.exp (ℓ (s • P.regularElement) + ℓ (X (n Z)) -
        ℓ (X (n ((P.oppositeDilation s).symm Z)))) *
      inner ℂ (v (c Z)) (F.val (c ((P.oppositeDilation s).symm Z) : E)) ∂λchart := by
  let f (k : K) := inner ℂ (v k) (F.val ((a s)⁻¹ * (k : E)))
  obtain ⟨D, hD, hcont, _⟩ := F.property.1
  have hcontF : Continuous F.val := hD ▸ hcont []
  have hf : Continuous f := continuous_inner.comp
    (v.continuous.prodMk (hcontF.comp (continuous_const.mul continuous_subtype_val)))
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hs (k : K) (hk : k ∉ Ω) : f k = 0 := by
    have he := P.inducedSmooth_apply_coverKANCoordinates p hp hP F ((a s)⁻¹ * (k : E))
    have hkc : κ ((a s)⁻¹ * (k : E)) ∉ Ω :=
      fun h => hk ((P.coverCompactCoordinate_inv_split_mem_oppositeCell_iff p hp hP s k).mp h)
    simp only [f, he, hF _ hkc, smul_zero, inner_zero_right]
  change (∫ k, f k ∂μ) = _
  rw [P.integral_coverOppositeCompactProduct p hp hP μ η f hfi hs]
  refine integral_congr_ae (ae_of_all _ fun Z => ?_)
  have hfiber (m : M) : f (Φ (Z, m)) = f (c Z) := by
    let m' : P.coverM p := ⟨((m : K) : E), m.property⟩
    have hcv : v (Φ (Z, m)) = σ m'⁻¹ (v (c Z)) := hv (c Z) m'
    have he : (a s)⁻¹ * (Φ (Z, m) : E) = ((a s)⁻¹ * (c Z : E)) * (m' : E) := by
      simp only [coverOppositeCompactProduct, Subgroup.coe_mul, m', mul_assoc]
    have hinner := (LinearMap.norm_map_iff_inner_map_map (σ m'⁻¹).toLinearMap).mp (hσ m'⁻¹)
    dsimp only [f]
    rw [hcv, he, P.inducedSmooth_apply_mul_coverM p hp F]
    exact hinner _ _
  have hvalue := P.inducedSmooth_apply_inv_split_mul_oppositeDilation p hp hP F s
    ((P.oppositeDilation s).symm Z)
  rw [LinearEquiv.apply_symm_apply] at hvalue
  simp only [hfiber, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    f, hvalue, inner_smul_right]

include η hσ hv in
/-- The pointwise weight in the integral is the positive power used to
localize the compact seed. -/
theorem coverSplitMatrixCoefficient_localized (hr : P.IsAmbientRegular) (s : ℝ)
    (seed : C(K, V)) {N : ℕ} (hN : N ≠ 0)
    (hF : ∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) :
    P.coverSplitMatrixCoefficient p μ F v s =
      Complex.exp (ℓ (s • P.regularElement)) * ∫ Z : W,
        Complex.exp (ℓ (X (n Z)) - ℓ (X (n ((P.oppositeDilation s).symm Z)))) *
        (ω ((P.oppositeDilation s).symm Z) : ℂ) ^ N *
        inner ℂ (v (c Z)) (seed (c ((P.oppositeDilation s).symm Z))) ∂λchart := by
  have hs (k : K) (hk : k ∉ Ω) : F.val (k : E) = 0 := by
    have hw : P.coverCompactOppositeWeight p k = 0 :=
      by_contra fun h => hk (P.mk_mem_range_coverOppositeCompactCoordinate_of_weight_ne_zero
        p hp hP hr k h)
    simp only [hF, coverLocalizedCompactSection_apply, hw, Complex.ofReal_zero, zero_pow hN,
      zero_smul]
  rw [P.coverSplitMatrixCoefficient_eq_integral_opposite p hp hP μ η hσ F v hv s hs,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  dsimp only
  rw [hF, coverLocalizedCompactSection_apply, inner_smul_right, add_sub_assoc, Complex.exp_add]
  simp only [mul_assoc, coverOppositeCoordinateWeight]

end Langlands.RealReductive.ParabolicPair
