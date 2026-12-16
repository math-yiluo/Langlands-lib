import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteInsert
import Langlands.Covering.KazhdanPatterson.KPRankTwoScatteringWord
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalVector
import Langlands.Global.AdelicCanonicalL2Smoothing
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CompactlySupported CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global.GeneralLinearGroupPoints Langlands.Correspondence Langlands.Unramified CompletionPadic
  Langlands.Global.RestrictionSplitCentre Langlands.Automorphic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "A" => AdelicGL F 2
local notation "eGL" => adelicHomeomorph F 2
local notation "ef" => finiteHomeomorph F 2
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- A global test that applies the indicated outside Hecke word after
convolution by `u`, simultaneously on all continuous scalar functions. -/
def RealizesSectionWord (l : Words) (u v : C_c(H, ℂ)) : Prop :=
  ∀ φ : H → ℂ, Continuous φ → ∀ x : A,
    rightConvolution F G v φ ((eGL).symm x) =
      sectionWord V l (fun y => rightConvolution F G u φ ((eGL).symm y)) x

private theorem continuous_embedding (v : FinitePlace F) :
    Continuous fun g => (ef).symm (FiniteAdelicGL.localInclusion F 2 v g) :=
  (ef).symm.continuous.comp (FiniteAdelicGL.localInclusion F 2 v).continuous

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

private local instance (v : FinitePlace F) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1

theorem exists_sectionWordTest (K : Subgroup (InfiniteAdelicGroupPoints F G))
    {u : C_c(H, ℂ)} (hu : IsLeftFiniteTestFunction F G K u) (hu' : IsAdelicTestFunction F G u)
    (l : Words) : ∃ v : C_c(H, ℂ), IsLeftFiniteTestFunction F G K v ∧ IsAdelicTestFunction F G v ∧
      RealizesSectionWord V l u v := by
  induction l with
  | nil => exact ⟨u, hu, hu', fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨w, m, k⟩ := a
    obtain ⟨v, hv, hv', he⟩ := ih
    let j := fun g => (ef).symm (FiniteAdelicGL.localInclusion F 2 w.val g)
    let C := fun τ : TopologicalSpace (FiniteLocalGL F 2 w.val) => @Continuous _ _ τ _ j
    have hj : Continuous j := (congrArg C (FiniteAdelicGL.localGL_topology_eq F w.val 2)).mp
      (continuous_embedding w.val)
    let L := padicField w.val
    let f := ordinaryTest (p := residuePrime w.val) L m k
    let t := Hecke.HeckeAlgebra.toTestFunction _ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
      (sphericalHaar L 1) (sphericalOpenSubgroup L 1) (sphericalOpenSubgroup_isCompact L 1) f)
    obtain ⟨v', hv₁, hv₂, h⟩ := exists_finiteInsert K (sphericalHaar L 1) j hj t
      t.locallyConstant t.hasCompactSupport hv hv'
    refine ⟨v', hv₁, hv₂, fun φ hφ x => ?_⟩
    rw [rightConvolution, h (fun g => φ ((eGL).symm x * g)) (hφ.comp (continuous_const.mul continuous_id)), sectionWord]
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    change t g * (∫ y, v y * φ ((eGL).symm x * (ofFinite F G (j g) * y)) ∂Measure.haar) =
      t g * sectionWord V l (fun y => rightConvolution F G u φ ((eGL).symm y)) (x * sectionPlace w.val g)
    rw [← he φ hφ]
    have ha : ofFinite F G (j g) = (eGL).symm (sectionPlace w.val g) := by
      apply (eGL).injective
      rw [adelicHomeomorph_ofFinite, ContinuousMulEquiv.apply_symm_apply]
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl
    rw [ha, map_mul, rightConvolution]
    simp only [mul_assoc]

local notation "hGL" => isConnectedReductive_generalLinear F (Fin 2)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "dg" => (Measure.haar : Measure H)

private theorem coefficient_convolution (u : C_c(H, ℂ)) (hu : Integrable u dg)
    (T : L₂ →L[ℂ] ℂ) (b : L₂) (x : H) :
    rightConvolution F G u (fun g => T (R g b)) x = T (R x (canonicalL2IntegratedAction hGL u hu b)) := by
  have hi : Integrable (fun g => u g • R g b) dg :=
    (u.continuous.smul (continuous_canonicalL2RightAction_orbit hGL b)).integrable_of_hasCompactSupport
      u.hasCompactSupport.smul_right
  change _ = (T.comp (R x)) (∫ g, u g • R g b ∂dg)
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  simp only [rightConvolution, map_mul, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rfl

set_option maxHeartbeats 4500000 in
private theorem sectionWord_coefficient (T : L₂ →L[ℂ] ℂ) (b : L₂) (l : Words) (x : A) :
    sectionWord V l (fun y => T (R ((eGL).symm y) b)) x =
      T (R ((eGL).symm x) (ordinaryWordOperator V l b)) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨w, m, k⟩ := a
    let L := padicField w.val
    let f := ordinaryTest (p := residuePrime w.val) L m k
    let t := Hecke.HeckeAlgebra.toTestFunction _ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
      (sphericalHaar L 1) (sphericalOpenSubgroup L 1) (sphericalOpenSubgroup_isCompact L 1) f)
    let c := ordinaryWordOperator V l b
    have hi : Integrable (fun g => t g • R (kpLinearPlaceMap F 1 w.val g) c) (sphericalHaar L 1) :=
      (t.continuous.smul (continuous_ordinaryAction w.val c)).integrable_of_hasCompactSupport
        t.hasCompactSupport.smul_right
    rw [sectionWord]
    change _ = (T.comp (R ((eGL).symm x)))
      (∫ g, t g • R (kpLinearPlaceMap F 1 w.val g) c ∂sphericalHaar L 1)
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    change t g * sectionWord V l _ (x * sectionPlace w.val g) =
      T (R ((eGL).symm x) (t g • R (kpLinearPlaceMap F 1 w.val g) c))
    have he : (eGL).symm (x * sectionPlace w.val g) = (eGL).symm x * kpLinearPlaceMap F 1 w.val g := by
      rw [map_mul (eGL).symm, kpLinearPlaceMap_adelic]
      rfl
    rw [ih, he, map_mul (R) ((eGL).symm x), map_smul (R ((eGL).symm x)), map_smul T, smul_eq_mul]
    rfl

/-- A test realizing the word on scalar sections also realizes the product
on the full canonical Hilbert space. -/
theorem RealizesSectionWord.operator {l : Words} {u v : C_c(H, ℂ)} (h : RealizesSectionWord V l u v)
    (hu : Integrable u dg) (hv : Integrable v dg) :
    canonicalL2IntegratedAction hGL v hv = ordinaryWordOperator V l * canonicalL2IntegratedAction hGL u hu := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  let T := innerSL ℂ a
  have hh := h (fun g => T (R g b)) (T.continuous.comp (continuous_canonicalL2RightAction_orbit hGL b)) 1
  simp only [coefficient_convolution v hv T b, coefficient_convolution u hu T b,
    sectionWord_coefficient, map_one] at hh
  exact hh

end Langlands.KazhdanPatterson.RankTwoMoments
