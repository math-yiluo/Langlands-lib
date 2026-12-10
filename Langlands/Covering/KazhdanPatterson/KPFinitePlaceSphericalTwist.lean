import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceUnramifiedHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinTwist
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies

/-! # The unramified twist of finite-place inducing characters and scalar sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField IsDedekindDomain KTheory ValuativeRel Langlands.Global PrimitiveAdelicHeight
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)
  (hv : (.inl v : NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Bᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "hpowᵥ" => kpFinitePlace_rootsOfUnity_pow v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v
local notation "Mᵥ" => leviPreimage (singletons (m + 1)) Cᵥ

/-- Under the normalized integral splitting, the unramified twist of a canonical tame inducing
character stays canonical tame and has unramified central character. If the original central
character is the restriction of the adelic character, this agreement persists after twisting. -/
def KPFinitePlaceSphericalTwistStatement
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) : Prop :=
  IsKPNormalizedIntegralSplitData Cᵥ Bᵥ hnᵥ →
  P.IsCanonicalTame Cᵥ Bᵥ c →
  P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω →
  ∀ ν : Fin (m + 1) → ℂ,
    let z := fun i => kpFiniteHeightParameter v (ν i)
    let Pν := KPPrincipalSeriesCharacter.unramifiedTwist hϖᵥ Cᵥ Bᵥ P z
    Pν.IsCanonicalTame Cᵥ Bᵥ c ∧
      Pν.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
        (kpEisensteinTwist D₀ c ν ω) ∧
      IsKPUnramifiedCentralCharacter Cᵥ Hᵥ c hpowᵥ hdiagᵥ Pν.centralCharacter

private theorem kpFinitePlace_torusTwist_eq_multiplier (z : Fin (m + 1) → ℂˣ) (t : Mᵥ) :
    kpUnramifiedTorusCharacter hϖᵥ Cᵥ z t = kpUnramifiedMultiplier hϖᵥ z t.val := by
  have h := kpUnramifiedIwasawaMultiplier_diagonalUnits_mul hϖᵥ z (kpTorusCoordinates Cᵥ t) 1
  rw [mul_one, diagonalUnits_kpTorusCoordinates Cᵥ t,
    kpUnramifiedIwasawaMultiplier_one, mul_one] at h
  exact h.symm

include hcoeff in
private theorem kpFinitePlace_centerTwist_eq_height (ν : Fin (m + 1) → ℂ) (t : Subgroup.center Mᵥ) :
    (kpUnramifiedTorusCharacter hϖᵥ Cᵥ (fun i => kpFiniteHeightParameter v (ν i)) t.val : ℂ) =
      borelHeightCharacter ν (kpPowerCenterCoordinates D₀ c
        (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t)) := by
  let j := kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t
  let d := kpPowerCenterCoordinates D₀ c j
  have hd : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ j) d := by
    rw [← kpPowerCenterCoordinates_spec D₀ c j]
    refine ⟨_, 1, ⟨(mul_one _).symm, (borelDiagonal K (m + 1) d).property, one_mem _⟩, fun i => ?_⟩
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, d]
  have h := kpFinitePlaceUnramifiedHeight v D₀ ν ((eᵥ).symm t.val.val)
  change borelIwasawaHeightCharacter ν (kpNumberFieldAdelicProjection D₀ j) =
    (kpUnramifiedIwasawaMultiplier hϖᵥ (fun i => kpFiniteHeightParameter v (ν i))
      ((eᵥ).symm t.val.val).right : ℂ) at h
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hd,
    kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v] at h
  rw [kpFinitePlace_torusTwist_eq_multiplier]
  exact h.symm

/-- The unramified twist with finite height parameters multiplies each local scalar value
by the one-place adelic height, and it preserves agreement with the adelic central character. -/
def KPFinitePlaceFlatTwistStatement (B : LocalSplitData (projection Cᵥ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) : Prop :=
  P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω →
  ∀ ν : Fin (m + 1) → ℂ,
    let z := fun i => kpFiniteHeightParameter v (ν i)
    let Pν := KPPrincipalSeriesCharacter.unramifiedTwist hϖᵥ Cᵥ B P z
    Pν.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
      (kpEisensteinTwist D₀ c ν ω) ∧
    letI := B.topology
    ∀ (f : (P.principalSeries hnᵥ).obj) (y : (Cᵥ).Extension),
      Pν.scalarValue hnᵥ (P.unramifiedSectionEquiv hϖᵥ hnᵥ z f) y =
        kpLocalHeightCharacter D₀ ν (.inl v) ((eᵥ).symm y) * P.scalarValue hnᵥ f y

set_option maxRecDepth 1500 in
set_option maxHeartbeats 1000000 in
theorem kpFinitePlaceFlatTwist (B : LocalSplitData (projection Cᵥ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) :
    KPFinitePlaceFlatTwistStatement hζ c hc ρ hcoeff hJ s hs v B P ω := by
  intro hcenter ν z Pν
  constructor
  · apply MonoidHom.ext
    intro t
    let j := kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t
    apply Units.ext
    change (P.centralCharacter t : ℂ) * (kpUnramifiedTorusCharacter hϖᵥ Cᵥ z t.val : ℂ) =
      (kpEisensteinTwist D₀ c ν ω j : ℂ)
    rw [hcenter, kpEisensteinTwist_apply,
      kpFinitePlace_centerTwist_eq_height hζ c hc ρ hcoeff hJ s hs v ν t]
    rfl
  · let : TopologicalSpace (Cᵥ).Extension := B.topology
    intro f y
    rw [P.unramifiedSectionEquiv_scalarValue]
    change (kpUnramifiedIwasawaMultiplier hϖᵥ z y.right : ℂ) * P.scalarValue hnᵥ f y =
      kpLocalHeightCharacter D₀ ν (.inl v) ((eᵥ).symm y) * P.scalarValue hnᵥ f y
    have h := kpFinitePlaceUnramifiedHeight v D₀ ν ((eᵥ).symm y)
    rw [kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v] at h
    rw [h]

set_option maxHeartbeats 1000000 in
theorem kpFinitePlaceSphericalTwist
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) :
    KPFinitePlaceSphericalTwistStatement hζ c hc ρ hcoeff hJ s hs v hv P ω := by
  intro hB hP hcenter ν z Pν
  have hcan : Pν.IsCanonicalTame Cᵥ Bᵥ c := by
    refine ⟨hP.1, fun t ht => ?_⟩
    have ht' : projection Cᵥ t.val.val ∈ Conductor.integralSubgroup (ValuativeRel.valuation Fᵥ).integer m := by
      obtain ⟨b, hb⟩ := ht
      rw [← hb, (Bᵥ).projects, Conductor.mem_integralSubgroup]
      have hb' : b.val ∈ (Bᵥ).base.toSubgroup := b.property
      rw [hB.1] at hb'
      exact hb'
    change P.character t * kpUnramifiedTorusCharacter hϖᵥ Cᵥ z t.val = 1
    rw [hP.2 t ht, kpFinitePlace_torusTwist_eq_multiplier,
      kpUnramifiedMultiplier_eq_one_of_integral hϖᵥ z ht', mul_one]
  refine ⟨hcan, (kpFinitePlaceFlatTwist hζ c hc ρ hcoeff hJ s hs v Bᵥ P ω hcenter ν).1, ?_⟩
  intro t ht
  apply hcan.2
  exact sectionMap_diagonalUnits_mem_range Cᵥ Bᵥ hnᵥ hB
    (fun i => (FML.unitGroup Fᵥ).pow_mem (ht i) n)

end Langlands.KazhdanPatterson.WeilHilbertSymbol
