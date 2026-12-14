import Langlands.Global.AdelicCompactHeightWavePacketLinear

/-! # Finite sums of translates on one-dimensional height packets -/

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

local notation "H" => (Fin 1 → ℝ)
local notation "A" => AdelicGroupPoints F G
local notation "S" => smoothHeightProfiles
variable (φ : AdelicGroupPoints F G → ℂ) (e : (Fin 1 → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (σ : Fin 1 → ℝ)
local notation "s₀" => realToComplexParameter P (e σ)
local notation "e₀" => ((2 * Real.pi) • e)
local notation "U" => IsIwasawaCompact.compactHeightWavePacket hK φ e σ
local notation "param" t:max => (s₀ + imaginaryParameter F P (e₀ t))

variable {Idx : Type*} (s : Finset Idx) (a : Idx → ℂ) (u : Idx → AdelicGroupPoints F G)

/-- A finite weighted sum of right translates on adelic functions. -/
def finiteRightTranslateSum (f : A → ℂ) (g : A) : ℂ := ∑ i ∈ s, a i * f (g * u i)

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  [IsClosedImmersion p.hom.hom.left] in
theorem IsIwasawaCompact.summable_compactHeightLine
    (hm : hK.HasCompactHeightMajorant φ e σ) (t : H) (g : A) :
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
defining series at every frequency of a dominated line. -/
theorem IsIwasawaCompact.finiteRightTranslateSum_series
    (hm : hK.HasCompactHeightMajorant φ e σ) (t : H) (c : ℂ)
    (hc : ∀ g, finiteRightTranslateSum s a u (hK.parameterTwist φ (param t)) g =
      c * hK.parameterTwist φ (param t) g) (g : A) :
    finiteRightTranslateSum s a u (hK.eisensteinSeries φ (param t)) g =
      c * hK.eisensteinSeries φ (param t) g := by
  have hs (i : Idx) := hK.summable_compactHeightLine φ e σ hm t (g * u i)
  simp only [finiteRightTranslateSum, IsIwasawaCompact.eisensteinSeries, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => (hs i).mul_left (a i))]
  apply tsum_congr
  intro j
  simpa only [finiteRightTranslateSum, IsIwasawaCompact.eisensteinTerm, mul_assoc] using
    hc (((j.out : rationalSubgroup F G) : A) * g)

/-- The packet of a profile difference is the difference of the finite
translate sum and the scalar multiple of the packet, provided the Laplace
multiplier is the corresponding difference of eigenvalues. -/
theorem IsIwasawaCompact.compactHeightWavePacket_difference
    (hφ : Continuous φ) (hm : hK.HasCompactHeightMajorant φ e σ)
    (m : H → ℂ) (c : ℂ)
    (hc : ∀ t g, finiteRightTranslateSum s a u (hK.parameterTwist φ (param t)) g =
      m t * hK.parameterTwist φ (param t) g)
    (f f' : S) (hf : ∀ t, compactHeightSpectralCoefficient f'.val σ t =
      (m t - c) * compactHeightSpectralCoefficient f.val σ t) (g : A) :
    U f'.val g = finiteRightTranslateSum s a u (U f.val) g - c * U f.val g := by
  let E := fun (y : A) (t : H) => hK.eisensteinSeries φ (param t) y
  let b := compactHeightSpectralCoefficient f.val σ
  have hi (y : A) : Integrable fun t => b t * E y t :=
    hK.integrable_compactHeightPacket_at φ e σ hφ hm f y
  have hi' (i : Idx) : Integrable fun t => a i * (b t * E (g * u i) t) :=
    (hi _).const_mul _
  simp only [IsIwasawaCompact.compactHeightWavePacket, IsIwasawaCompact.shiftedEisensteinWavePacket,
    finiteRightTranslateSum, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi' i),
    ← integral_sub (integrable_finsetSum _ (fun i _ => hi' i)) ((hi g).const_mul c)]
  apply integral_congr_ae
  filter_upwards with t
  have he := hK.finiteRightTranslateSum_series φ e σ s a u hm t (m t) (hc t) g
  change (∑ i ∈ s, a i * E (g * u i) t) = m t * E g t at he
  change compactHeightSpectralCoefficient f'.val σ t * E g t =
    (∑ i ∈ s, a i * (b t * E (g * u i) t)) - c * (b t * E g t)
  rw [hf]
  change (m t - c) * b t * E g t = _
  simp_rw [mul_left_comm (a _) (b t), ← Finset.mul_sum, he]
  ring

end Langlands.Global.AdelicGroupPoints
