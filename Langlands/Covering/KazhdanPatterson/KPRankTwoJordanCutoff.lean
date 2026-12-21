import Langlands.Covering.KazhdanPatterson.KPRankTwoCuspFlags
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalLevi
import Langlands.Covering.KazhdanPatterson.KPRankTwoBadClassWindows

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported
open private root_coroot_eval from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 5000000
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ
local notation "R₀" => kpTraceNormOneEmbedding F 2
local notation "Γ" => rationalSubgroup F G
local notation "e" => adelicHomeomorph F 2
local notation "j" => RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv F 2
local notation "B" => parabolicRationalImage (Standard.parabolicHom (𝓕).i (𝓕).ν ∅)
local notation "z" => splitHeight F hK hρ
open Langlands.GeneralLinear.BlockShape (singletons singletons_mem_parabolic_iff)

/-- The Jordan representative as a member of the rational subgroup of the adelic group. -/
def jordanPoint (a : Fˣ) : Γ := (j).symm (jordanElement a)

theorem jordanPoint_val (a : Fˣ) : (jordanPoint F a).val = (e).symm (R₀ (jordanElement a)).val := by
  apply (e).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  change adelicEquiv F 2 _ = AdelicGL.rational F 2 _
  rw [← RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv, jordanPoint,
    MulEquiv.apply_symm_apply]

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

theorem mem_borelRationalImage_iff (x : Γ) : x.val ∈ B ↔ (j x).val.IsUpperTriangular := by
  let S : Langlands.Global.StandardIndex F G (𝓕).i (𝓕).ν := ⟨∅,Set.empty_subset _⟩
  have hS : S = blockIndex F 2 (singletons 2) := Subtype.ext (singletonBlockIndex_empty F).symm
  with_unfolding_all change x.val ∈ parabolicRationalImage ((𝓕).p S) ↔ _
  rw [hS, ← singletons_mem_parabolic_iff,
    ← mem_parabolicRationalSubgroup_blockIndex_iff]
  constructor
  · rintro ⟨y,hy,hyx⟩
    exact (show y = x from Subtype.ext hyx) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

omit [NumberField F] in
private theorem jordan_conjugator_upper (a : Fˣ) (x : RationalGL F 2)
    (hx : (x * jordanElement a * x⁻¹).val.IsUpperTriangular) : x.val.IsUpperTriangular := by
  let y := x * jordanElement a * x⁻¹
  have hy : y.val 1 0 = 0 := hx (by decide)
  have he : y * x = x * jordanElement a := inv_mul_cancel_right _ _
  have h₀ := congrArg (fun w : RationalGL F 2 => w.val 1 0) he
  have h₁ := congrArg (fun w : RationalGL F 2 => w.val 1 1) he
  simp [Matrix.mul_apply, Fin.sum_univ_two, jordanElement_val,hy] at h₀ h₁
  have hc : x.val 1 0 = 0 := by
    by_contra hn
    have heq : y.val 1 1 = (a : F) := mul_right_cancel₀ hn (h₀.trans (mul_comm _ _))
    rw [heq] at h₁
    apply mul_ne_zero hn a.ne_zero
    linear_combination -h₁
  intro i k hik
  fin_cases i <;> fin_cases k <;> first | exact hc | contradiction

theorem singleRationalFlag_jordan (a : Fˣ) : SingleRationalFlag (𝓕).i (𝓕).ν (jordanPoint F a).val := by
  intro u hu hu'
  let x : Γ := ⟨u,hu⟩
  have h := (mem_borelRationalImage_iff F (x * jordanPoint F a * x⁻¹)).mp hu'
  rw [map_mul, map_mul, map_inv, jordanPoint, MulEquiv.apply_symm_apply] at h
  exact (mem_borelRationalImage_iff F x).mpr (jordan_conjugator_upper F a (j x) h)

/-- A translated window on a Jordan orbit is eventually specified by a single
height bound, uniformly for conjugates in a given compact set. -/
theorem eventually_jordan_window (b : H) (a : Fˣ) {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ r : ℝ in atTop, ∀ x : N, x⁻¹ * R₀ (jordanElement a) * x ∈ A →
      (leftQuotientMap Δ x ∈ C b r ↔ z (translatedBase F b x) ≤ r) := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY : 0 < RealTorusSpace.eval (T) α₀ Y := by rw [root_coroot_eval]; norm_num
  let t := (normOneTranslation F b).val
  let f := fun x : N => t⁻¹ * (e).symm x.val * t
  have hf : Continuous f := (continuous_const.mul ((e).symm.continuous.comp continuous_subtype_val)).mul continuous_const
  filter_upwards [eventually_heightCutoff_singleFlag hG hi (𝓕).generic hK hρ α₀ Y hα hY
    (jordanPoint F a).property (singleRationalFlag_jordan F a) (hA.image hf)] with r hr
  intro x hx
  refine (mem_splitQuotientCutoff F hK hρ b r x).trans ?_
  refine hr (translatedBase F b x) ⟨_, hx, ?_⟩
  simp only [f,translatedBase,t,jordanPoint_val,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,mul_inv_rev]
  group

end Langlands.KazhdanPatterson.RankTwoMoments
