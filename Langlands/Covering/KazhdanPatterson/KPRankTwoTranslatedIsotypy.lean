import Langlands.Covering.KazhdanPatterson.KPRankTwoThetaPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerMixedLift
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentReduction

/-! # Finite-place isotypy under archimedean translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

universe u

/-- Translation by a commuting element transports all the local intertwiners
and preserves isotypy of a space of functions. -/
theorem IsRightTranslationIsotypic.map_rightTranslation {G X V : Type*} [Group G] [Group X]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} {j : G →* X}
    {W : Submodule ℂ (X → ℂ)} (hW : IsRightTranslationIsotypic ρ j W)
    (a : X) (ha : ∀ g, Commute a (j g)) :
    IsRightTranslationIsotypic ρ j (W.map (Whittaker.rightTranslation ℂ X a)) := by
  let R := Whittaker.rightTranslation ℂ X
  have hT (T : V →ₗ[ℂ] X → ℂ) (h : T ∈ rightTranslationIntertwiners ρ j W) :
      (R a).comp T ∈ rightTranslationIntertwiners ρ j (W.map (R a)) := by
    refine ⟨fun v => ⟨T v, h.1 v, rfl⟩, fun g v => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.2 g v]
    exact DFunLike.congr_fun ((ha g).map R).eq (T v)
  rw [isRightTranslationIsotypic_iff] at hW ⊢
  constructor
  · obtain ⟨T, ht, hne⟩ := hW.1
    refine ⟨_, hT T ht, fun he => hne ?_⟩
    ext v x
    have he' : T v (x * a⁻¹ * a) = 0 := congrFun (LinearMap.congr_fun he v) (x * a⁻¹)
    change T v x = 0
    simpa only [inv_mul_cancel_right] using he'
  · apply (Submodule.map_mono (f := R a) hW.2).trans
    rw [Submodule.map_iSup]
    refine iSup_le fun T => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun ht => ?_
    rw [← LinearMap.range_comp]
    exact le_iSup₂_of_le _ (hT T ht) le_rfl

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 800000 in
/-- Right translation by the archimedean factor used for the rational character
change preserves the exceptional type at each finite place. -/
theorem IsKPFinitePlaceExceptionalIsotypic.rankTwo_archimedeanTranslate
    {ω : kpPowerCenterPreimage D₀ 0 →* ℂˣ} (v : Global.FinitePlace K)
    {W : Submodule ℂ ((D₀).cocycle.Extension → ℂ)}
    (hW : IsKPFinitePlaceExceptionalIsotypic hζ 0 hc ρ hJ s hs ε hε ω v W)
    (t : (D₀).RestrictedLocalCovers) :
    IsKPFinitePlaceExceptionalIsotypic hζ 0 hc ρ hJ s hs ε hε ω v
      (W.map (Whittaker.rightTranslation ℂ _ (kpRankTwoWhittakerArchimedeanTranslate D₀ t))) := by
  intro Dv hDv P hP g hg _ μ hμ I hI
  have hv := hW Dv hDv P hP g hg μ hμ I hI
  exact IsRightTranslationIsotypic.map_rightTranslation hv _ fun x =>
    kpRankTwoWhittakerArchimedeanTranslate_commute D₀ t v
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).symm x)

end Langlands.KazhdanPatterson
