import Langlands.Covering.KazhdanPatterson.KPTraceRealScalarMatch
import Langlands.Covering.KazhdanPatterson.KPTraceDoubleAssembly
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnimodularity
import Langlands.Representation.Archimedean.TransposeHaar

/-! # Reduction of real matching to transfer from an Abel identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open KTheory NumberField GeneralLinear JacquetLanglands KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Analysis Langlands.Archimedean Langlands.Hecke RealTriangularLift
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped Classical Matrix.Norms.Operator CompactlySupported
attribute [local instance] trivialCoefficientAction

section Abel
variable {m : ℕ} {E : Type} [Group E] [TopologicalSpace E]
local notation "G" => (Langlands.GeneralLinear m ℝ)
local notation "K" => (unitaryCompact ℝ m)

/-- A spherical function and a positive spin radial function whose upper entry
integrals agree with the determinant correction and doubling of the log diagonal. -/
def RealSpinCover.IsAbelPair (D : RealSpinCover m E) (f : C_c(G,ℂ)) (u : E → ℂ) : Prop :=
  (∀ k : K, ∀ g, f (k.val * g) = f g) ∧ (∀ k : K, ∀ g, f (g * k.val) = f g) ∧
  Continuous u ∧ HasCompactSupport u ∧ D.IsPositiveSpinRadial u ∧
  ∀ t : Fin m → ℝ, (detFactor t : ℂ) * (∫ z, f ((linear m).entry t z)) =
    ∫ z, u (D.entry ((2 : ℝ) • t) z)

variable [MeasurableSpace (Langlands.GeneralLinear m ℝ)] [BorelSpace (Langlands.GeneralLinear m ℝ)]
    (μ : Measure (Langlands.GeneralLinear m ℝ)) [μ.IsHaarMeasure]

private theorem realPower_biinvariant (R : ℝ) (j : ℕ) :
    let f := compactlySupportedMulConvolutionPowers μ (realSource m R) j
    (∀ k : K, ∀ g, f (k.val * g) = f g) ∧ (∀ k : K, ∀ g, f (g * k.val) = f g) := by
  induction j with
  | zero => exact ⟨realSource_left R,realSource_right R⟩
  | succ j ih =>
    let f := realSource m R
    let W := compactlySupportedMulConvolutionPowers μ f j
    constructor
    · intro k g
      change convolutionIntegral μ f W (k.val * g) = convolutionIntegral μ f W g
      rw [convolutionIntegral,convolutionIntegral, ← integral_mul_left_eq_self
        (fun y => f y * W (y⁻¹ * (k.val * g))) k.val]
      simp only [show ∀ y, f (k.val * y) = f y from realSource_left R k, mul_inv_rev,
        mul_assoc, inv_mul_cancel_left]
    · intro k g
      change convolutionIntegral μ f W (g * k.val) = convolutionIntegral μ f W g
      unfold convolutionIntegral
      apply integral_congr_ae
      filter_upwards with y
      rw [← mul_assoc, show W (y⁻¹ * g * k.val) = W (y⁻¹ * g) from ih.2 k _]

variable [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]

theorem RealSpinCover.exists_isAbelPair_powers (D : RealSpinCover m E) (σ : Measure E)
    [σ.IsHaarMeasure] [σ.IsMulRightInvariant] :
    ∃ a : ℝ, 0 < a ∧ ∀ (R : ℝ) (j : ℕ),
      D.IsAbelPair (compactlySupportedMulConvolutionPowers μ (realSource m R) j)
        (D.spinPower σ a R j) := by
  let : MeasurableSpace (upperUnipotent m ℝ) := borel _
  have : BorelSpace (upperUnipotent m ℝ) := ⟨rfl⟩
  obtain ⟨a,ha,h⟩ := D.exists_abel_spinPower σ μ
  refine ⟨a,ha,fun R j => ?_⟩
  let W := compactlySupportedMulConvolutionPowers σ (D.test (realTarget m R)) j
  obtain ⟨hl,hr⟩ := realPower_biinvariant μ R j
  refine ⟨hl, hr,continuous_const.mul W.continuous,W.hasCompactSupport.mul_left,
    D.spinPower_radial σ a R j,fun t => ?_⟩
  simpa only [abel_eq_integral_entry] using h R j t
end Abel

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "T" => (C.datum.localCocycle w)
local notation "E" => (NormalizedTwoCocycle.Extension T)
local notation "D" => (C.realPlaceSpinCover hv)
local notation "G" => (GeneralLinear (r+1) ℝ)

/-- The local implication from the Abel identity to the scalar translate comparison. -/
def RealAbelTransfer (hv : v.IsReal) : Prop :=
  letI := C.topology w
  ∀ (f : C_c(G,ℂ)) (u : E → ℂ), (C.realPlaceSpinCover hv).IsAbelPair f u →
    ∀ x : GeneralLinear (r+1) K, IsRegularElliptic (x ^ 2) →
    ∀ (h : GeneralLinear (r+1) ℂ) (z : Fin (r+1) → ℂˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * h = diagonalUnits z →
      C.RealScalarMatch v x (kpTraceArchStarSign (by decide) v z) (f ∘ realLinearModel hv (r+1)) u

theorem admitsDoubleMatch_of_abelTransfer (H : C.RealAbelTransfer hv) : C.AdmitsDoubleMatch v := by
  let := C.topology
  have := C.group
  intro _ _ μ _ _ _ ν _ _ _ _ _ _ _ m p σ _ _ _ ξ η R h
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  obtain ⟨_,_,_⟩ := kpTrace_local_cover_topology T (C.proj w)
  have : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μ.IsMulRightInvariant := isMulRightInvariant_archimedeanGL ℝ (r+1) μ
  have hk : IsCompact ((D).proj.ker : Set E) := by
    have he : (D).proj.ker = (projection T).ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, C.realPlaceSpinCover_proj hv,
        map_eq_one_iff _ (realLinearModel hv (r+1)).injective]
    rw [he, ← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact (Set.finite_range _).isCompact
  have : σ.IsMulRightInvariant := isMulRightInvariant_of_openMap_compact_ker
    (D).proj (D).continuous_proj (D).covering.isOpenMap hk σ μ
  obtain ⟨a,ha,hpair⟩ := (D).exists_isAbelPair_powers μ σ
  obtain ⟨d,hd,havg⟩ := C.exists_realAveragedMatch hv m p ξ η h
  refine ⟨fun j y => (d : ℂ) * (D).spinPower σ a R j y,
    ArchCoverPowersAt.rescale C σ _ hd (C.archCoverPowersAt_real hv σ ha R), ?_⟩
  intro k x hx g z hz
  rw [doubleLinearPower_real μ ν hv]
  have hpair' := hpair R (2*k+1)
  obtain ⟨hf,hk',_⟩ := realLinearPower_input hv μ R (2*k+1)
  exact havg x _ hx.isRegularSemisimple _ _ hf hk' hpair'.2.2.1 hpair'.2.2.2.1
    hpair'.2.2.2.2.1 (H _ _ hpair' x hx g z hz)

end KPTraceCoverData
end Langlands.KazhdanPatterson
