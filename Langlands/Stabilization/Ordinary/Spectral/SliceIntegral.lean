import Langlands.Stabilization.Ordinary.Spectral.NormOneSquareProof
import Langlands.Stabilization.Ordinary.Spectral.FiniteRegularity

/-! Extension of a centrally projected convolution to the ambient infinite group. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 130000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set NumberField
open scoped CategoryTheory.MonObj CompactlySupported Pointwise Topology Manifold ContDiff Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary Langlands.Analysis

namespace Langlands.Stabilization.Ordinary.Spectral.SliceIntegral

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left]

local notation "I∞" => InfiniteAdelicGroupPoints F G

section Local

variable [LocallyOfFiniteType G.X.hom]
    {T : Type*} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (dt : Measure T) [IsFiniteMeasureOnCompacts dt]

/-- Local compact control of the full integrand suffices even when the weight
alone does not have compact support. -/
theorem smooth {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (g : I∞ → T → ℂ) {w : T → ℂ} (hw : Continuous w)
    {j : T → I∞} (hj : Continuous j) {φ : I∞ → ℂ} (hφ : φ ∈ InfinitePlotSmoothFunctions F G)
    (he : ∀ a t, g a t = w t * φ (j t * a))
    (hc : ∀ U : Set I∞, IsCompact U → ∃ S : Set T, IsCompact S ∧
      ∀ a ∈ U, ∀ t ∉ S, g a t = 0) :
    (fun a => ∫ t, g a t ∂dt) ∈ InfinitePlotSmoothFunctions F G := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hd
  refine (isPlotSmooth_iff_contMDiff F G hd (fun a => ∫ t, g a t ∂dt)).mpr ?_
  intro a
  obtain ⟨U,hU,ha⟩ := exists_compact_mem_nhds a
  obtain ⟨S,hS,hg⟩ := hc U hU
  obtain ⟨b,hb,hbc,-,-⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hS isOpen_univ (subset_univ S)
  let v := fun t => (b t : ℂ) * w t
  have hv : Continuous v := (Complex.continuous_ofReal.comp b.continuous).mul hw
  have hvc : HasCompactSupport v :=
    ((show HasCompactSupport b from hbc).comp_left Complex.ofReal_zero).mul_right
  have hs := NormOneSquareProof.integral_mul_mem_infinitePlotSmooth hd dt hv hvc hj hφ
  apply ((isPlotSmooth_iff_contMDiff F G hd
    (fun y => ∫ t, v t * φ (j t * y) ∂dt)).mp hs a).congr_of_eventuallyEq
  filter_upwards [ha] with x hx
  apply integral_congr_ae
  filter_upwards with t
  change g x t = (b t : ℂ) * w t * φ (j t * x)
  rw [mul_assoc, ← he]
  by_cases ht : t ∈ S
  · rw [hb ht, Pi.one_apply, Complex.ofReal_one, one_mul]
  · rw [hg x hx t ht, mul_zero]

end Local

variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {X : Subgroup Y}
    {Z : Subgroup X} (hx : IsClosed (X : Set Y)) (hz : IsClosed (Z : Set X))
    (h : C_c(X, ℂ)) (k : C_c(Y, ℂ)) (χ : Z →* Circle) (x : X)

/-- Keep the right kernel on the ambient group so that the insertion `a`
need not preserve the height domain. -/
def integrand (a : Y) (t : Z × X) : ℂ :=
  h t.2 * (χ t.1 : ℂ) * k (t.2.val⁻¹ * t.1.val.val * a * x.val)

include hx hz in
theorem compact {U : Set Y} (hu : IsCompact U) :
    ∃ S : Set (Z × X), IsCompact S ∧
      ∀ a ∈ U, ∀ t ∉ S, integrand h k χ x a t = 0 := by
  let S := (fun z : Z => z.val.val) ⁻¹'
    ((Subtype.val '' tsupport h) * tsupport k * {x.val⁻¹} * U⁻¹)
  have hs : IsCompact S := hz.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hx.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((((h.hasCompactSupport.image continuous_subtype_val).mul k.hasCompactSupport).mul
        isCompact_singleton).mul hu.inv))
  refine ⟨S ×ˢ tsupport h,hs.prod h.hasCompactSupport,?_⟩
  rintro a ha ⟨z,y⟩ ho
  by_contra hn
  obtain ⟨hw,hk⟩ := mul_ne_zero_iff.mp hn
  have hy := subset_tsupport h (mul_ne_zero_iff.mp hw).1
  apply ho
  refine ⟨?_,hy⟩
  refine ⟨_, ⟨_, ⟨_, ⟨y,hy,rfl⟩, _, subset_tsupport k hk, rfl⟩, x.val⁻¹, rfl, rfl⟩,
    a⁻¹, inv_mem_inv.mpr ha, ?_⟩
  change y.val * (y.val⁻¹ * z.val.val * a * x.val) * x.val⁻¹ * a⁻¹ = z.val.val
  group

variable [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (dz : Measure Z) (dx : Measure X) [IsFiniteMeasureOnCompacts dz]
    [IsFiniteMeasureOnCompacts dx] [SFinite dz] [SFinite dx] [SecondCountableTopology X]

include hx hz in
theorem on_subgroup (hχ : Continuous χ)
    (k₀ : C_c(X, ℂ)) (hk : ∀ y : X, k₀ y = k y.val) (a : X) :
    (∫ t, integrand h k χ x a.val t ∂dz.prod dx) =
      CentralLift.project dz χ (compactlySupportedMulConvolution dx h k₀) (a * x) := by
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have hcont : Continuous (integrand h k χ x a.val) :=
    ((h.continuous.comp continuous_snd).mul
      (continuous_subtype_val.comp (hχ.comp continuous_fst))).mul
        (k.continuous.comp ((((continuous_subtype_val.comp continuous_snd).inv.mul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).mul
            continuous_const).mul continuous_const))
  obtain ⟨S,hs,he⟩ := compact hx hz h k χ x (isCompact_singleton (x := a.val))
  have hcs : HasCompactSupport (integrand h k χ x a.val) :=
    HasCompactSupport.intro hs (he _ (mem_singleton _))
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport hcs)]
  unfold CentralLift.project
  apply integral_congr_ae
  filter_upwards with z
  rw [compactlySupportedMulConvolution_apply, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [hk, ← mul_assoc z.val, ← mul_assoc y⁻¹, ← mul_assoc y⁻¹]
  exact mul_right_comm _ _ _

end Langlands.Stabilization.Ordinary.Spectral.SliceIntegral
