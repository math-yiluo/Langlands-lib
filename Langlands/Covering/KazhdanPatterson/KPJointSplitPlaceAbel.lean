import Langlands.Covering.KazhdanPatterson.KPJointSplitOrbital
import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceWeight

/-! # Localizing the split Abel weight in triangular coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration NumberField
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "z₀" => placeCutoffCoordinate hi hK hρ α₀ Y
local notation "P" => Adeles F × (↥(jordanCompact F))
local notation "S" => RegularSplitPair F
local notation "r" => fun s => diagonalUnits F (splitShearScale F s)
variable (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)
  (b : AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))

/-- The coroot at the inverse relative difference. -/
def splitShearCoroot (s : S) : H :=
  (e).symm (δ (fun i => diagonalUnits F (![splitShearScale F s, (splitShearScale F s)⁻¹] i)))

/-- An adelic representative for the translated orbit in triangular coordinates. -/
def splitAbelBase (s : S) (x : P) : H :=
  translatedBase F b (normOneShear F (Multiplicative.ofAdd ((r s).val * x.1)) * x.2.val)

theorem continuous_splitAbelBase (s : S) : Continuous (splitAbelBase F b s) :=
  (continuous_translatedBase F b).comp
    (((continuous_normOneShear F).comp (continuous_const.mul continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))

local notation "B" => splitAbelBase F b
local notation "R" => splitShearCoroot F

/-- The second flag has its bottom row divided by the shear scale. -/
def placeAbelWeight (s : S) (v : Place F) (x : P) : ℝ :=
  z₀ v (B s x) + z₀ v (R s * (splitSwap F * B s x))

local notation "W" => placeAbelWeight F hK hρ b

theorem continuous_placeAbelWeight (s : S) (v : Place F) : Continuous (W s v) := by
  have hz := continuous_placeCutoffCoordinate hi hK hρ α₀ Y v
  have h := continuous_splitAbelBase F b s
  exact (hz.comp h).add (hz.comp (continuous_const.mul (continuous_const.mul h)))

theorem placeAbelWeight_eq (s : S) (v : Place F) (x : P) :
    W s v x = placeSplitOrbitWeight F hK hρ hmax b v (splitAbelOrbit F s x) + z₀ v (R s) := by
  change z₀ v (B s x) + z₀ v (R s * (splitSwap F * B s x)) =
    (z₀ v (B s x) + z₀ v (splitSwap F * B s x)) + z₀ v (R s)
  obtain ⟨u,hu⟩ := placePart_diagonal F v
    (fun i => diagonalUnits F (![splitShearScale F s, (splitShearScale F s)⁻¹] i))
  change placePart F G v (R s) = _ at hu
  have hz : splitHeight F hK hρ 1 = 0 := cutoffCoordinate_of_mem hi hK hρ α₀ Y K.one_mem
  have h (y : H) : z₀ v (R s * y) = z₀ v (R s) + z₀ v y := by
    change splitHeight F hK hρ (placePart F G v (R s * y)) =
      splitHeight F hK hρ (placePart F G v (R s)) + _
    rw [map_mul,hu, cutoffCoordinate_diagonal]
    have h₁ := cutoffCoordinate_diagonal F hK hρ u 1
    rw [mul_one, hz, add_zero] at h₁
    rw [h₁]
    rfl
  rw [h,add_comm (z₀ v (R s)), add_assoc]

include hmax in
theorem hasSum_placeAbelWeight (s : S) (x : P) :
    HasSum (fun v => W s v x) (splitOrbitWeight F hK hρ b (splitAbelOrbit F s x)) := by
  have h := hasSum_placeCutoffCoordinate hi hK hρ α₀ Y hmax (R s)
  have he : splitHeight F hK hρ (R s) = 0 := by
    have hz : splitHeight F hK hρ 1 = 0 := cutoffCoordinate_of_mem hi hK hρ α₀ Y K.one_mem
    rw [← mul_one (R s), splitShearCoroot, cutoffCoordinate_diagonal, hz]
    simp only [splitLog, IdeleAbsoluteValue.full_diagonalUnits, sub_self, zero_div, add_zero]
  have h' := (hasSum_placeSplitOrbitWeight F hK hρ hmax b (splitAbelOrbit F s x)).add h
  change HasSum _ (_ + splitHeight F hK hρ (R s)) at h'
  rw [he, add_zero] at h'
  exact h'.congr_fun fun v => placeAbelWeight_eq F hK hρ hmax b s v x

include hmax in
theorem eventually_placeAbelWeight_eq_zero (s : S) {A : Set P} (hA : IsCompact A) :
    ∀ᶠ v in cofinite, ∀ x ∈ A, W s v x = 0 := by
  have h := continuous_splitAbelBase F b s
  have h₁ : Continuous (fun x => R s * (splitSwap F * B s x)) :=
    continuous_const.mul (continuous_const.mul h)
  filter_upwards [eventually_placeCutoffCoordinate_eq_zero hi hK hρ α₀ Y hmax (hA.image h),
    eventually_placeCutoffCoordinate_eq_zero hi hK hρ α₀ Y hmax (hA.image h₁)] with v hv hw x hx
  rw [placeAbelWeight,hv _ ⟨x,hx,rfl⟩,hw _ ⟨x,hx,rfl⟩,zero_add]

variable [MeasurableSpace (Adeles F × (↥(jordanCompact F)))] [BorelSpace (Adeles F × (↥(jordanCompact F)))]
  (μ₀ : Measure (Adeles F × (↥(jordanCompact F))))

/-- A single local weight on a global triangular kernel. -/
def placeAbelIntegral (s : S) (g : P → ℂ) (v : Place F) : ℂ :=
  ∫ x, (W s v x : ℂ) * g x ∂μ₀

local notation "J" => placeAbelIntegral F hK hρ b μ₀

include hmax in
theorem finite_placeAbelIntegral [IsFiniteMeasureOnCompacts μ₀] (s : S) {g : P → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    (Function.support (J s g)).Finite ∧ HasSum (J s g)
      (∫ x, (splitOrbitWeight F hK hρ b (splitAbelOrbit F s x) : ℂ) * g x ∂μ₀) := by
  have hfin := eventually_cofinite.mp (eventually_placeAbelWeight_eq_zero F hK hρ hmax b s hc)
  let V := hfin.toFinset
  have hV (v : Place F) (hv : v ∉ V) (x : P) (hx : g x ≠ 0) : W s v x = 0 := by
    by_contra hn
    exact hv (hfin.mem_toFinset.mpr fun h => hn (h x (subset_tsupport g hx)))
  have hz (v : Place F) (hv : v ∉ V) : J s g v = 0 := by
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun x => ?_
    change (W s v x : ℂ) * g x = 0
    by_cases hx : g x = 0
    · rw [hx, mul_zero]
    · rw [hV v hv x hx, Complex.ofReal_zero, zero_mul]
  refine ⟨V.finite_toSet.subset (fun v hv => Classical.byContradiction (fun hn => hv (hz v hn))), ?_⟩
  have hint (v) : Integrable (fun x => (W s v x : ℂ) * g x) μ₀ :=
    ((Complex.continuous_ofReal.comp (continuous_placeAbelWeight F hK hρ b s v)).mul hg
      ).integrable_of_hasCompactSupport hc.mul_left
  suffices (∑ v ∈ V, J s g v) =
      (∫ x, (splitOrbitWeight F hK hρ b (splitAbelOrbit F s x) : ℂ) * g x ∂μ₀) by
    rw [← this]
    exact hasSum_sum_of_ne_finset_zero hz
  unfold placeAbelIntegral
  rw [← integral_finsetSum V (fun v _ => hint v)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∑ v ∈ V, (W s v x : ℂ) * g x) = (splitOrbitWeight F hK hρ b (splitAbelOrbit F s x) : ℂ) * g x
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hx : g x = 0
  · rw [hx,mul_zero,mul_zero]
  · have hs : HasSum (fun v => W s v x) (∑ v ∈ V, W s v x) :=
      hasSum_sum_of_ne_finset_zero fun v hv => hV v hv x hx
    rw [hs.unique (hasSum_placeAbelWeight F hK hρ hmax b s x)]

end Langlands.KazhdanPatterson.RankTwoMoments
