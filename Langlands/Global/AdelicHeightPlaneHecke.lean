import Langlands.Global.AdelicCompactHeightWavePacketHecke

/-! # Finite sums of translates on height packets in arbitrary dimension -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Analysis Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

variable {n : ℕ}
local notation "H" => (Fin n → ℝ)
local notation "A" => AdelicGroupPoints F G
local notation "V" => EuclideanSpace ℝ (Fin n)
variable (φ : AdelicGroupPoints F G → ℂ) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (σ : Fin n → ℝ)
local notation "s₀" => realToComplexParameter P (e σ)
local notation "e₀" => ((2 * Real.pi) • e)
local notation "U" => IsIwasawaCompact.compactHeightWavePacket hK φ e σ
local notation "param" t:max => (s₀ + imaginaryParameter F P (e₀ t))

variable {Idx : Type*} (s : Finset Idx) (a : Idx → ℂ) (u : Idx → AdelicGroupPoints F G)

/-- A compact-set majorant for the real shift of the defining series. -/
def IsIwasawaCompact.HasHeightPlaneMajorant : Prop :=
  ∀ C : Set A, IsCompact C → ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
    ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ s₀ g a‖ ≤ u a

variable (hφ : Continuous φ) (hm : hK.HasHeightPlaneMajorant φ e σ)
private theorem continuous_slice {Y : Type*} [TopologicalSpace Y] {k : H × Y → ℂ}
    (h : Continuous k) (y : Y) : Continuous (fun t => k (t, y)) :=
  h.comp (continuous_id.prodMk continuous_const)

include hφ hm in
private theorem packetPlane_continuous (g : A) :
    Continuous (fun t : H => hK.eisensteinSeries φ
      (s₀ + imaginaryParameter F P (e₀ t)) g) := by
  have h := hK.continuous_eisensteinSeries_alongShift φ hφ s₀ e₀ hm
  exact continuous_slice h g

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom] [IsClosedImmersion p.hom.hom.left] in
include hm in
private theorem packetPlane_bound (g : A) :
    ∃ c : ℝ, ∀ t : H, ‖hK.eisensteinSeries φ (s₀ + imaginaryParameter F P (e₀ t)) g‖ ≤ c := by
  obtain ⟨u, hu, hb⟩ := hm {g} isCompact_singleton
  have hb₀ : ∀ a, ‖hK.eisensteinTerm φ s₀ g a‖ ≤ u a := fun a => hb a g (Set.mem_singleton g)
  exact ⟨∑' a, u a, fun t => hK.norm_eisensteinSeries_alongShift_le φ s₀ (e₀ t) g hu hb₀⟩

private theorem integrable_times_bounded {f g : H → ℂ} (hf : Integrable f) (hg : Continuous g)
    (hb : ∃ c : ℝ, ∀ t, ‖g t‖ ≤ c) : Integrable (fun t => f t * g t) := by
  obtain ⟨c, hc⟩ := hb
  exact hf.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hc)

include hφ hm in
theorem IsIwasawaCompact.integrable_compactHeightPacket_plane {f : V → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (g : A) :
    Integrable fun t : H => compactHeightSpectralCoefficient f σ t *
      hK.eisensteinSeries φ (s₀ + imaginaryParameter F P (e₀ t)) g := by
  have hI := (hK.mellinWeightedSection_compactHeight φ e σ hf hs).1
  exact integrable_times_bounded hI (packetPlane_continuous hK φ e σ hφ hm g)
    (packetPlane_bound hK φ e σ hm g)

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  [IsClosedImmersion p.hom.hom.left] in
theorem IsIwasawaCompact.summable_compactHeightPlane
    (hm : hK.HasHeightPlaneMajorant φ e σ) (t : H) (g : A) :
    Summable (hK.eisensteinTerm φ (param t) g) := by
  obtain ⟨b, hb, hbound⟩ := hm {g} isCompact_singleton
  refine Summable.of_norm_bounded hb (fun c => ?_)
  have he (y : A) : ‖hK.heightPower (imaginaryParameter F P (e₀ t)) y‖ = 1 := by
    rw [hK.norm_heightPower, EisensteinLine.parameterRealPart_imaginaryParameter']
    simp
  have h := hbound c g (Set.mem_singleton g)
  simpa only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist,
    hK.heightPower_add', norm_mul, he, mul_one] using h

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  [IsClosedImmersion p.hom.hom.left] in
/-- A scalar identity on a twisted inducing section passes through the
defining series at every frequency of a dominated contour. -/
theorem IsIwasawaCompact.finiteRightTranslateSum_series_plane
    (hm : hK.HasHeightPlaneMajorant φ e σ) (t : H) (c : ℂ)
    (hc : ∀ g, finiteRightTranslateSum s a u (hK.parameterTwist φ (param t)) g =
      c * hK.parameterTwist φ (param t) g) (g : A) :
    finiteRightTranslateSum s a u (hK.eisensteinSeries φ (param t)) g =
      c * hK.eisensteinSeries φ (param t) g := by
  have hs (i : Idx) := hK.summable_compactHeightPlane φ e σ hm t (g * u i)
  simp only [finiteRightTranslateSum, IsIwasawaCompact.eisensteinSeries, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => (hs i).mul_left (a i))]
  apply tsum_congr
  intro j
  simpa only [finiteRightTranslateSum, IsIwasawaCompact.eisensteinTerm, mul_assoc] using
    hc (((j.out : rationalSubgroup F G) : A) * g)

/-- The packet of a profile difference is the difference of the finite
translate sum and the scalar multiple of the packet, provided the Laplace
multiplier is the corresponding difference of eigenvalues. -/
theorem IsIwasawaCompact.compactHeightWavePacket_difference_plane
    (hφ : Continuous φ) (hm : hK.HasHeightPlaneMajorant φ e σ)
    (m : H → ℂ) (c : ℂ)
    (hc : ∀ t g, finiteRightTranslateSum s a u (hK.parameterTwist φ (param t)) g =
      m t * hK.parameterTwist φ (param t) g)
    {f f' : V → ℂ} (hfc : ContDiff ℝ (⊤ : ℕ∞) f) (hfs : HasCompactSupport f)
    (hf : ∀ t, compactHeightSpectralCoefficient f' σ t =
      (m t - c) * compactHeightSpectralCoefficient f σ t) (g : A) :
    U f' g = finiteRightTranslateSum s a u (U f) g - c * U f g := by
  let E := fun (y : A) (t : H) => hK.eisensteinSeries φ (param t) y
  let b := compactHeightSpectralCoefficient f σ
  have hi (y : A) : Integrable fun t => b t * E y t :=
    hK.integrable_compactHeightPacket_plane φ e σ hφ hm hfc hfs y
  have hi' (i : Idx) : Integrable fun t => a i * (b t * E (g * u i) t) :=
    (hi _).const_mul _
  simp only [IsIwasawaCompact.compactHeightWavePacket, IsIwasawaCompact.shiftedEisensteinWavePacket,
    finiteRightTranslateSum, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi' i),
    ← integral_sub (integrable_finsetSum _ (fun i _ => hi' i)) ((hi g).const_mul c)]
  apply integral_congr_ae
  filter_upwards with t
  have he := hK.finiteRightTranslateSum_series_plane φ e σ s a u hm t (m t) (hc t) g
  change (∑ i ∈ s, a i * E (g * u i) t) = m t * E g t at he
  change compactHeightSpectralCoefficient f' σ t * E g t =
    (∑ i ∈ s, a i * (b t * E (g * u i) t)) - c * (b t * E g t)
  rw [hf]
  change (m t - c) * b t * E g t = _
  simp_rw [mul_left_comm (a _) (b t), ← Finset.mul_sum, he]
  ring

end Langlands.Global.AdelicGroupPoints
