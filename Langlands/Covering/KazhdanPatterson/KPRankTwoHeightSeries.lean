import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalHeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinCutoff
import Langlands.Global.AdelicParabolicConvolution

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

open _root_.MeasureTheory Filter Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology ENNReal
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

variable (α : characterLattice T) (Y : V T)
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "Z" => quotientCutoff hi hK hρ α Y
variable [IsAffine G.X.left]
local notation "φ" => canonicalNormOneQuotientHomeomorph F G hG
local notation "dQ" => normOneRationalQuotientHaarMeasure F G
local notation "dC" => canonicalMeasure F G


local notation "C" => canonicalHeightCutoff hG hi hK hρ α Y
local notation "Γ" => canonicalRationalSubgroup F G
variable {X J : Type*} {f g : J → X → AdelicGroupPoints F G → ℂ}
  (hf : ∀ j x, ∀ δ ∈ canonicalRationalSubgroup F G, ∀ y, f j x (δ * y) = f j x y)
  (hg : ∀ j x, ∀ δ ∈ canonicalRationalSubgroup F G, ∀ y, g j x (δ * y) = g j x y)
  (κ : ℝ)

/-- Pair of scaled coefficients evaluated on representatives of the canonical quotient. -/
def canonicalProduct (f g : J → X → AdelicGroupPoints F G → ℂ) (j : J)
    (z : CanonicalQuotient F G × X) : ℂ :=
  f j z.2 z.1.out * starRingEnd ℂ (g j z.2 z.1.out) / (κ : ℂ) ^ 2

omit [IsAffineHom G.X.hom] in
include hf hg in
theorem canonicalProduct_pullback (j : J) (q : NormOneRationalQuotient F G) (x : X) :
    canonicalProduct κ f g j (φ q, x) = normOneProduct f g j (q, x) / (κ : ℂ) ^ 2 := by
  have he : φ q = LeftCosetSpace.mk Γ (q.out : AdelicGroupPoints F G) := by
    rw [coe_canonicalNormOneQuotientHomeomorph]
    exact congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G)) (Quotient.out_eq q).symm
  simp only [canonicalProduct, normOneProduct, he, LeftCosetSpace.apply_out_mk Γ (hf j x),
    LeftCosetSpace.apply_out_mk Γ (hg j x)]

variable [Countable J] [MeasurableSpace X] {σ : Measure X} [SFinite σ]
local notation "U" => truncatedProduct hG hi D hK hρ Y

include hν hα hY hf hg in
/-- A canonical cutoff expansion is asymptotic to a series of norm-one truncated pairings
provided the scaled truncated products are absolutely integrable at arbitrarily large radii. -/
theorem tendsto_truncatedSeries_sub_canonical {L : Set (CanonicalQuotient F G) → ℂ}
    (hp : ∀ s, IsCompact s → SeriesIntegrable (((dC).restrict s).prod σ) (canonicalProduct κ f g) ∧
      L s = cutoffSeries ((dC).restrict s) σ (canonicalProduct κ f g))
    (hw : ∃ᶠ R in atTop, SeriesIntegrable ((dQ).prod σ)
      (fun j z => U f g R j z / (κ : ℂ) ^ 2)) :
    Tendsto (fun R => cutoffSeries dQ σ (U f g R) / (κ : ℂ) ^ 2 - L (C R)) atTop (𝓝 0) := by
  let p := fun j z => normOneProduct f g j z / (κ : ℂ) ^ 2
  let t := fun R j z => U f g R j z / (κ : ℂ) ^ 2
  have h (R : ℝ) : SeriesIntegrable (((dQ).restrict (Z R)).prod σ) p ∧
      L (C R) = cutoffSeries ((dQ).restrict (Z R)) σ p := by
    obtain ⟨hi₁, he⟩ := hp (C R) (isCompact_canonicalHeightCutoff hG hi hν D hK hρ α Y hα hY R)
    have htr := canonicalHeightCutoff_series hG hi hK hρ α Y R hi₁
    simp only [canonicalProduct_pullback hG hf hg κ] at htr
    exact ⟨htr.1, he.trans htr.2.symm⟩
  obtain ⟨c, hc⟩ := exists_commonCuspHeight hG hi hν hK hρ Y (by simpa [hα] using hY)
  obtain ⟨R₀, hw₀, h₀⟩ := (hw.and_eventually (eventually_ge_atTop (c / RealTorusSpace.eval T α Y))).exists
  have hi₀ := (div_le_iff₀ hY).mp h₀
  have hle : AdelicGroupPoints.rationalSubgroup F G ≤ Γ :=
    principal_le_rationalSubgroup F G (canonicalRestrictionTorus F G) (canonicalRestrictionComponent F G)
  have ht : ∀ᶠ R in atTop, ∀ j z, t R j z = if z.1 ∈ Z R then p j z else t R₀ j z := by
    filter_upwards [eventually_ge_atTop R₀] with R hR j z
    dsimp only [t, p]
    rw [truncatedProduct_eq hG hi hν D hK hρ α Y hα hY (f := f) (g := g)
      (fun i x δ hδ => hf i x δ (hle hδ)) (fun i x δ hδ => hg i x δ (hle hδ)) hc hi₀ hR]
    split <;> rfl
  have hl := (tendsto_cutoffSeries_sub
    (fun R => (isClosed_quotientCutoff hi hK hρ α Y R).measurableSet)
    (eventually_mem_quotientCutoff hi hK hρ α Y hα hY hc) (fun R => (h R).1) hw₀ ht).2
  apply hl.congr'
  refine Eventually.of_forall fun R => ?_
  simp only [(h R).2, cutoffSeries, t, integral_div, tsum_div_const]

open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open scoped CompactlySupported
variable {P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G}
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
  (E : J → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
local notation "H" => AdelicGroupPoints F G
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

/-- The convolved family with the relative parameter before the group argument. -/
def lineConvolution (u : C_c(H, ℂ)) (j : J) (x : Fin 1 → ℝ) (y : H) : ℂ :=
  convolvedEisenstein er u y (E j) x

include hν hα hY in
theorem tendsto_truncatedSeries_sub_diagonal (u v : C_c(H, ℂ))
    (hE : ∀ j x, IsLeftInvariantUnder F G Γ (E j (imaginaryParameter F P (er x).val)))
    (hp : ∀ s : Set (CanonicalQuotient F G), IsCompact s →
      let q := eisensteinPair er κ E u v
      (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dC).restrict s).prod ω) < ⊤ ∧
      (∀ j, Integrable (q j) (((dC).restrict s).prod ω)) ∧
      continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG u) (canonicalRow hG v) s =
        cutoffSeries ((dC).restrict s) ω q)
    (hw : ∃ᶠ R in atTop, SeriesIntegrable ((dQ).prod ω) (fun j z =>
      U (lineConvolution er E u) (lineConvolution er E v) R j z / (κ : ℂ) ^ 2)) :
    Tendsto (fun R => cutoffSeries dQ ω
      (U (lineConvolution er E u) (lineConvolution er E v) R) / (κ : ℂ) ^ 2 -
      continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG u) (canonicalRow hG v) (C R))
        atTop (𝓝 0) := by
  have ha (w : C_c(H, ℂ)) (j : J) (x : Fin 1 → ℝ) :
      IsLeftInvariantUnder F G Γ (lineConvolution er E w j x) :=
    rightConvolution_isLeftInvariantUnder (h := ⇑w) (hE j x)
  refine tendsto_truncatedSeries_sub_canonical hG hi hν D hK hρ α Y hα hY
    (f := lineConvolution er E u) (g := lineConvolution er E v) (ha u) (ha v) κ ?_ hw
  intro s hs
  exact ⟨⟨(hp s hs).1, (hp s hs).2.1⟩, (hp s hs).2.2⟩

end Langlands.KazhdanPatterson.RankTwoMoments
