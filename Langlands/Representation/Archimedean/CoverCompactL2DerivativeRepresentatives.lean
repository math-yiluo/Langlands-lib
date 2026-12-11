import Langlands.Representation.Archimedean.CoverCompactL2Parametrix
import Langlands.Representation.Archimedean.CoverCompactLeftWords

/-! # Continuous representatives of compact Haar square-norm derivatives -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory Multiplicative
open scoped Topology

namespace Langlands.RealReductive

open Langlands.Analysis Langlands.Archimedean
open OneParameterParametrix

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
-- Align the real scalar action used for orbit derivatives and integrals.
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (hp : IsFiniteCentralCover p)

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "H" => Lp V 2 μ
local notation "J" => ContinuousMap.toLp (E := V) 2 μ ℂ
local notation "λ₂" => compactLeftRegular (V := V) μ
local notation "γ" => R.compactOneParameter p

include hp in
private theorem exists_coverCompactL2DerivativeRepresentative :
    ∃ B : List 𝔨 → (List 𝔨 → H) →L[ℂ] C(K, V),
      ∀ F, R.IsCoverCompactL2LeftDerivativeFamily p μ F → ∀ w, J (B w F) = F w := by
  obtain ⟨N, word, S, hS⟩ := R.exists_coverCompactL2Parametrix p μ (V := V) hp
  refine ⟨fun w => ∑ j : Fin N, (S j).comp (ContinuousLinearMap.proj (word j ++ w)), ?_⟩
  intro F hF w
  simpa only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using hS F hF w

/-- A continuous linear map out of the product of Haar `L²` word spaces that
recovers the continuous representative of a selected word of a derivative family. -/
def RealReductiveGroup.coverCompactL2DerivativeRepresentative
    (w : List 𝔨) : (List 𝔨 → H) →L[ℂ] C(K, V) :=
  Classical.choose (exists_coverCompactL2DerivativeRepresentative R p μ hp) w

/-- The selected continuous representative has the given Haar `L²` class. -/
theorem RealReductiveGroup.toLp_coverCompactL2DerivativeRepresentative
    (F : List 𝔨 → H) (hF : R.IsCoverCompactL2LeftDerivativeFamily p μ F) (w : List 𝔨) :
    J (R.coverCompactL2DerivativeRepresentative p μ hp w F) = F w :=
  Classical.choose_spec (exists_coverCompactL2DerivativeRepresentative R p μ hp) F hF w

include hp in
private theorem hasDerivAt_coverCompactLeftTranslate_of_toLp (X : 𝔨) (u v : C(K, V))
    (h : HasDerivAt (fun t : ℝ => λ₂ (γ X (ofAdd t))⁻¹ (J u)) (J v) 0) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) u) v 0 := by
  let a (t : ℝ) := compactLeftTranslate (γ X (ofAdd t)) u
  let b (t : ℝ) := compactLeftTranslate (γ X (ofAdd t)) v
  have hb : Continuous b := continuous_compactLeftTranslate.comp
    (((R.continuous_compactOneParameter p hp X).comp continuous_ofAdd).prodMk continuous_const)
  have hD (t : ℝ) : HasDerivAt (fun s => J (a s)) (J (b t)) t := by
    have hγm (s t : ℝ) : γ (-X) (ofAdd (s + t)) =
        γ (-X) (ofAdd s) * γ (-X) (ofAdd t) := map_mul (γ (-X)) (ofAdd s) (ofAdd t)
    have hz : HasDerivAt (fun s : ℝ => λ₂ (γ (-X) (ofAdd s)) (J u)) (J v) 0 := by
      simpa only [R.compactOneParameter_neg p hp X] using h
    have ht : HasDerivAt (fun s : ℝ => λ₂ (γ (-X) (ofAdd s)) (J u))
        (λ₂ (γ (-X) (ofAdd t)) (J v)) t :=
      hasDerivAt_orbit_of_hasDerivAt_zero λ₂ hγm hz t
    simpa only [R.compactOneParameter_neg p hp X, compactLeftRegular_toLp, inv_inv, a, b] using ht
  have hFTC (s : ℝ) : a s - u = ∫ t in 0..s, b t := by
    apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
    rw [map_sub, ← (J).intervalIntegral_comp_comm (hb.intervalIntegrable 0 s)]
    simpa only [a, ofAdd_zero, map_one, compactLeftTranslate_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
        (((J).continuous.comp hb).intervalIntegrable 0 s)).symm
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hb.intervalIntegrable 0 0) hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hh := hd.add_const u
  simp only [b, ofAdd_zero, map_one, compactLeftTranslate_one] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    sub_eq_iff_eq_add.mp (hFTC s))

/-- The representatives of consecutive words satisfy the left derivative
identity in the supremum norm. -/
theorem RealReductiveGroup.hasDerivAt_coverCompactL2DerivativeRepresentative
    (F : List 𝔨 → H) (hF : R.IsCoverCompactL2LeftDerivativeFamily p μ F) (X : 𝔨) (w : List 𝔨) :
    HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t))
      (R.coverCompactL2DerivativeRepresentative p μ hp w F))
      (R.coverCompactL2DerivativeRepresentative p μ hp (X :: w) F) 0 := by
  apply hasDerivAt_coverCompactLeftTranslate_of_toLp R p μ hp X
  simpa only [R.toLp_coverCompactL2DerivativeRepresentative p μ hp F hF] using hF X w

/-- The representative of the empty word is smooth along compact right
translations. -/
theorem RealReductiveGroup.isSmoothAlong_coverCompactL2DerivativeRepresentative
    (F : List 𝔨 → H) (hF : R.IsCoverCompactL2LeftDerivativeFamily p μ F) :
    IsSmoothAlong γ (R.coverCompactL2DerivativeRepresentative p μ hp [] F) := by
  let D (w : List 𝔨) := R.coverCompactL2DerivativeRepresentative p μ hp w F
  let b := Module.finBasis ℝ 𝔨
  let DR := R.coverCompactRightDerivativeOfLeft p hp b D
  have h₀ : DR [] = D [] := R.coverCompactRightDerivativeOfLeft_nil p hp b D
  change IsSmoothAlong γ (D [])
  rw [← h₀]
  exact R.isSmoothAlong_of_coverCompactRightDerivativeFamily p DR
    (R.hasDerivAt_coverCompactRightDerivativeOfLeft p hp b D
      (R.hasDerivAt_coverCompactL2DerivativeRepresentative p μ hp F hF))

end Langlands.RealReductive
