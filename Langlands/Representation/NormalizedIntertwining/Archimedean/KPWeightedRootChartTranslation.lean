import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPWeightedRootCharts

/-! # Weighted root charts at arbitrary right translates -/

noncomputable section

open NumberField Set
open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The section obtained by translating the flat family and undoing its height twist. -/
def kpFlatBorelRightTranslate (φ : E → ℂ) (ν : Fin r → ℂ) (g : E) : E → ℂ :=
  flatBorelFamily p (fun y => flatBorelFamily p φ ν (y * g)) (-ν)

include hOpen hπ in
/-- Translating the flat family and undoing the height twist preserves the induced law.
Applying the height twist again recovers the translated flat family. -/
theorem kpFlatBorelRightTranslate_spec
    {σ : RationalGL K r →* E} (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    {χ : M →* ℂˣ} {φ : E → ℂ}
    (hφ : letI := D.adelicTopology; Continuous φ)
    (hLaw : letI := D.adelicTopology; IsBorelInducedLaw p U M hM χ φ)
    (ν : Fin r → ℂ) (g : E) :
    letI := D.adelicTopology
    Continuous (kpFlatBorelRightTranslate D φ ν g) ∧
      IsBorelInducedLaw p U M hM χ (kpFlatBorelRightTranslate D φ ν g) ∧
      ∀ y, flatBorelFamily p (kpFlatBorelRightTranslate D φ ν g) ν y =
        flatBorelFamily p φ ν (y * g) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let G (y : E) := flatBorelFamily p φ ν (y * g)
  let ψ := flatBorelFamily p G (-ν)
  let hT := kpPowerCenterPreimage_le_borelTorusPreimage D c
  have hF := isBorelInducedLaw_of_isFlatBorelFamily U hM hT hLaw
    (isFlatBorelFamily_flatBorelFamily p φ) ν
  have hG : IsBorelInducedLaw p U M hM (χ * borelTorusTwist hT ν) G := by
    refine ⟨fun m y => ?_, fun h x y => ?_⟩
    · simpa only [G, mul_assoc] using hF.1 m (y * g)
    · simpa only [G, mul_assoc] using hF.2 h x (y * g)
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  refine ⟨continuous_flatBorelFamily_apply hp
    ((continuous_flatBorelFamily_apply hp hφ ν).comp (continuous_id.mul_const g)) (-ν),
    isBorelInducedLaw_flatBorelFamily_neg U hM hT hG, ?_⟩
  intro y
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p y)
  exact (isFlatBorelFamily_flatBorelFamily p ψ ν y t ht).trans
    (eq_borelHeightCharacter_mul_flatBorelFamily_neg («p» := p) G ν ht).symm

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem flatBorelFamily_apply_of_mem_standardCompact
    (ψ : E → ℂ) (ν : Fin r → ℂ) {g : E} (hg : p g ∈ standardCompact K r) :
    flatBorelFamily p ψ ν g = ψ g := by
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
    borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν hg, one_mul]

include hOpen hπ in
/-- The real-place chart replaces a root argument by a compact rotation
against the same flat family at every right translate. -/
theorem exists_kpRealRankOneTranslatedWeightedChart
    (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D (.ofIsReal w.property) c
      (e.injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) x) : ℂ) = ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ B : C(ℝ, E),
      (∀ θ, p (B θ) = include∞ ((coords).symm (realPlaceAngleCompact w e θ))) ∧
      (∀ θ, p (B θ) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ (g : E) (ν : Fin r → ℂ) (x : ℝ),
          kpRealRankOneKernel D w e W φ g ν x =
            cotangentMellinWeight (kpRealRankOneParameter w e β ν) x •
              flatBorelFamily p φ ν (B (cotangentAngle x) * g) := by
  let _ := D.adelicTopology
  obtain ⟨B, hB, hCompact, hChart⟩ :=
    exists_kpRealRankOneWeightedChart D c hOpen hπ w e hA h01 U W hW χ β hβ
  refine ⟨B, hB, hCompact, fun {φ} hφ hLaw g ν x => ?_⟩
  obtain ⟨_, hψ, hG⟩ := kpFlatBorelRightTranslate_spec D c hOpen hπ U hφ hLaw ν g
  have h := hChart hψ (g := 1) (by rw [map_one]; exact (standardCompact K r).one_mem) ν x
  have hb := (flatBorelFamily_apply_of_mem_standardCompact D (kpFlatBorelRightTranslate D φ ν g) ν
    (hCompact (cotangentAngle x))).symm.trans (hG (B (cotangentAngle x)))
  simpa only [kpRealRankOneKernel, mul_one, hG, hb] using h

include hOpen hπ in
/-- The complex-place chart replaces a root argument by a compact unitary
argument against the same flat family at every right translate. -/
theorem exists_kpComplexRankOneTranslatedWeightedChart
    (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D (.ofIsComplex w.property) c
      (e.injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) x) : ℂ) = ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ B : C(ℝ × ℝ, E),
      (∀ x, p (B x) = include∞ ((coords).symm (complexPlaceSignedPolarAngleCompact w e x))) ∧
      (∀ x : ℝ × ℝ, p (B (Real.arcsin x.1, x.2)) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ (g : E) (ν : Fin r → ℂ) (z : ℂ),
          kpComplexRankOneKernel w e D W φ g ν z =
            polarMellinWeight (kpComplexRankOneParameter w e β ν) z •
              flatBorelFamily p φ ν (B (polarMellinAngleCoordinates z) * g) := by
  let _ := D.adelicTopology
  obtain ⟨B, hB, hCompact, hChart⟩ :=
    exists_kpComplexRankOneWeightedChart D c hOpen hπ w e hA h01 U W hW χ β hβ
  refine ⟨B, hB, hCompact, fun {φ} hφ hLaw g ν z => ?_⟩
  obtain ⟨hψC, hψ, hG⟩ := kpFlatBorelRightTranslate_spec D c hOpen hπ U hφ hLaw ν g
  have h := hChart hψC hψ (g := 1) (by rw [map_one]; exact (standardCompact K r).one_mem) ν z
  have hz : p (B (polarMellinAngleCoordinates z)) ∈ standardCompact K r :=
    hCompact (radialParameter ‖z‖, Complex.arg z)
  have hb := (flatBorelFamily_apply_of_mem_standardCompact D
    (kpFlatBorelRightTranslate D φ ν g) ν hz).symm.trans
      (hG (B (polarMellinAngleCoordinates z)))
  simpa only [kpComplexRankOneKernel, mul_one, hG, hb] using h

end Langlands.KazhdanPatterson
