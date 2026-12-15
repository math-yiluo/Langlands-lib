import Langlands.Covering.KazhdanPatterson.KPRankTwoQuotientCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoSeriesTail
import Langlands.Global.ArthurNormOneTruncation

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

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
open Filter
variable (α : characterLattice T) (Y : V T)
local notation "E" => RealTorusSpace.eval T α
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "Q" => NormOneRationalQuotient F G
local notation "A" => HeightCutoff hi hK hρ α Y
local notation "Z" => quotientCutoff hi hK hρ α Y
open MeasureTheory
open scoped _root_.Topology

variable {J X : Type*}

/-- The ordinary product at a norm-one representative, with spectral label and parameter. -/
def normOneProduct (f g : J → X → H → ℂ) (j : J) (z : Q × X) : ℂ :=
  f j z.2 z.1.out * starRingEnd ℂ (g j z.2 z.1.out)

/-- Apply Arthur truncation separately to the two factors before taking their product. -/
def truncatedProduct (f g : J → X → H → ℂ) (R : ℝ) (j : J) (z : Q × X) : ℂ :=
  normOneTruncation hG hi D hK hρ (R • Y) (fun y => f j z.2 y) z.1.out *
    starRingEnd ℂ (normOneTruncation hG hi D hK hρ (R • Y) (fun y => g j z.2 y) z.1.out)

local notation "U" => truncatedProduct hG hi D hK hρ Y
variable {f g : J → X → AdelicGroupPoints F G → ℂ}
  (hf : ∀ j x, ∀ δ ∈ rationalSubgroup F G, ∀ y, f j x (δ * y) = f j x y)
  (hg : ∀ j x, ∀ δ ∈ rationalSubgroup F G, ∀ y, g j x (δ * y) = g j x y)

include hν hα hY hf hg in
theorem truncatedProduct_eq {c R₀ R : ℝ} (hc : CommonCuspHeight hi hK hρ c)
    (h₀ : c ≤ R₀ * E Y) (hR : R₀ ≤ R) (j : J) (z : Q × X) :
    U f g R j z = if z.1 ∈ Z R then normOneProduct f g j z else U f g R₀ j z := by
  unfold truncatedProduct normOneProduct
  simp only [normOneTruncation_restrict hG hi D hK hρ hν]
  rw [truncation_heightCutoff hG hi hν D hK hρ α Y hα hY hc h₀ hR _ (hf j z.2),
    truncation_heightCutoff hG hi hν D hK hρ α Y hα hY hc h₀ hR _ (hg j z.2)]
  by_cases hz : (z.1.out : H) ∈ A R
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left (show z.1 ∈ Z R from hz)]
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right (show z.1 ∉ Z R from hz)]

variable [IsAffine G.X.left] [Countable J] [MeasurableSpace X]
  {m : Measure (NormOneRationalQuotient F G)} [SFinite m] {σ : Measure X} [SFinite σ]

include hν hα hY hf hg in
/-- One absolutely integrable truncation controls the exterior error along the whole ray. -/
theorem tendsto_truncatedSeries_sub {c R₀ : ℝ} (hc : CommonCuspHeight hi hK hρ c)
    (h₀ : c ≤ R₀ * E Y)
    (hp : ∀ R, SeriesIntegrable ((m.restrict (Z R)).prod σ) (normOneProduct f g))
    (ht : SeriesIntegrable (m.prod σ) (U f g R₀)) :
    (∀ᶠ R in atTop, SeriesIntegrable (m.prod σ) (U f g R)) ∧
    Tendsto (fun R => cutoffSeries m σ (U f g R) -
      cutoffSeries (m.restrict (Z R)) σ (normOneProduct f g)) atTop (𝓝 0) := by
  refine tendsto_cutoffSeries_sub (fun R => (isClosed_quotientCutoff hi hK hρ α Y R).measurableSet)
    (eventually_mem_quotientCutoff hi hK hρ α Y hα hY hc) hp ht ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR
  exact truncatedProduct_eq hG hi hν D hK hρ α Y hα hY hf hg hc h₀ hR

end Langlands.KazhdanPatterson.RankTwoMoments
