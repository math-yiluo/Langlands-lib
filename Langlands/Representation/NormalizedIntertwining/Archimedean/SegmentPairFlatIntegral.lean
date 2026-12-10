import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPairFlatSection
import Langlands.Representation.NormalizedIntertwining.Archimedean.StageInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockSwapComparison

/-!
# Continuation of the two-block flat intertwining integral

The common center exponent contributes a fixed determinant power in the
open cell. The signed Weyl representative contributes a scalar Levi
character. Both factors are entire at fixed Levi and compact arguments.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.RankinSelberg
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K] {r t : ℕ}

local notation "N" => r + t + 2
local notation "𝓑" => blockShape r t
local notation "G" => GeneralLinear (r + t + 2) K
local notation "X₀" => Matrix (Fin (t + 1)) (Fin (r + 1)) K
local notation "σ" => swapBlocks

private def absDet (g : G) : ℂ :=
  (((normalizedDeterminantAbs K N g : ℝ≥0ˣ) : ℝ≥0) : ℝ)

private theorem absDet_ne_zero (g : G) : absDet g ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs K N g).ne_zero)

private theorem commonExponent_weight (z : ℂ) (g : G) :
    exponentWeight 𝓑 (fun _ => z) g = absDet g ^ z := by
  rw [exponentWeight_eq_blockFlatWeight]
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := 𝓑) g
  rw [FlatWeight.toFun_iwasawa, FlatSection.leviPower]
  have hu : normalizedDeterminantAbs K N u.val = 1 := by
    change normalizedAbsUnits K (determinant u.val) = 1
    rw [Stages.determinant_of_mem_unipotent 𝓑 u.2, map_one]
  have hm : normalizedDeterminantAbs K N ((𝓑).leviEmbedding K m) =
      ∏ i, normalizedDeterminantAbs K ((𝓑).size i) (m i) := by
    have h := Stages.determinant_parabolic 𝓑 ((𝓑).leviInParabolic K m)
    rw [BlockShape.leviProjection_section] at h
    change determinant ((𝓑).leviEmbedding K m) = _ at h
    simp only [normalizedDeterminantAbs, MonoidHom.comp_apply, h, map_prod]
  unfold absDet
  rw [map_mul, map_mul, hu, hm, Stages.normalizedDeterminantAbs_of_mem k.2, one_mul, mul_one]
  simp_rw [Shahidi.complexPower_apply]
  change (∏ i : Fin 2, (↑↑↑(normalizedDeterminantAbs K ((𝓑).size i) (m i)) : ℂ) ^ z) =
    (↑↑↑(∏ i : Fin 2, normalizedDeterminantAbs K ((𝓑).size i) (m i)) : ℂ) ^ z
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  exact (Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) z).symm

private theorem flatValue_commonExponent (π : Blocks K 𝓑) (f : inducedKFinite π 0)
    (s : Fin 2 → ℂ) (g : G) :
    (changeExponents 𝓑 π 0 s f).val g =
      absDet g ^ (s 0) * segmentPairFlatValue π f (s 0 - s 1) g := by
  have hs : s = (fun _ => s 0) + zeroFirstCenter (s 0 - s 1) := by
    funext i
    fin_cases i
    · simp [zeroFirstCenter]
    · simp [zeroFirstCenter]
  have h := congrFun (changeExponents_coe π 0 s f) g
  have h' := congrFun (changeExponents_coe π 0 (zeroFirstCenter (s 0 - s 1)) f) g
  change (changeExponents 𝓑 π 0 s f).val g =
    exponentWeight 𝓑 (s - (0 : Fin 2 → ℂ)) g * f.val g at h
  change segmentPairFlatValue π f (s 0 - s 1) g =
    exponentWeight 𝓑 (zeroFirstCenter (s 0 - s 1) - (0 : Fin 2 → ℂ)) g * f.val g at h'
  rw [h, h', sub_zero, sub_zero, ← mul_assoc, ← commonExponent_weight, ← exponentWeight_add]
  exact congrArg (fun e : Fin (𝓑).length → ℂ => exponentWeight 𝓑 e g * f.val g) hs

private theorem absDet_openCell (g : G) (X : X₀) :
    absDet (openCellWeyl K r t * openCellUnipotent K r t X * g) = absDet g := by
  unfold absDet
  rw [map_mul]
  have h : normalizedDeterminantAbs K N
      (openCellWeyl K r t * openCellUnipotent K r t X) = 1 := by
    apply Units.ext
    apply NNReal.eq
    rw [normalizedDeterminantAbs_apply, norm_det_openCell]
    simp
  rw [h, one_mul]

private theorem characterInducingMultiplier_differentiable
    (χ : ∀ i : Fin (𝓑).length, GeneralLinear ((𝓑).size i) K →* ℂˣ) (m : (𝓑).Levi K) :
    Differentiable ℂ (fun s : Fin (𝓑).length → ℂ => characterInducingMultiplier χ s m) := by
  let d (i : Fin 2) (s : Fin 2 → ℂ) :=
    (↑↑↑(normalizedDeterminantAbs K ((𝓑).size i) (m i)) : ℂ) ^
      (s i + (blockHalfExponent (𝓑).size i : ℂ))
  have hweight (i : Fin 2) : Differentiable ℂ (d i) := by
    have hi : Differentiable ℂ (fun s : Fin 2 → ℂ =>
        s i + (blockHalfExponent (𝓑).size i : ℂ)) := (differentiable_apply i).add_const _
    exact hi.const_cpow
      (.inl (by exact_mod_cast Units.ne_zero (normalizedDeterminantAbs K ((𝓑).size i) (m i))))
  have h : Differentiable ℂ (fun s : Fin (𝓑).length → ℂ => inducingCharacter 𝓑 s m) := by
    change Differentiable ℂ (fun s : Fin 2 → ℂ => ∏ i : Fin 2, d i s)
    rw [show (fun s : Fin 2 → ℂ => ∏ i : Fin 2, d i s) = d 0 * d 1 from
      funext fun s => Fin.prod_univ_two (fun i => d i s)]
    exact (hweight 0).mul (hweight 1)
  exact h.mul_const (∏ i, (χ i (m i) : ℂ))

private theorem characterInducingMultiplier_ne_zero
    (χ : ∀ i : Fin (𝓑).length, GeneralLinear ((𝓑).size i) K →* ℂˣ) (s : Fin (𝓑).length → ℂ)
    (m : (𝓑).Levi K) :
    characterInducingMultiplier χ s m ≠ 0 := by
  unfold characterInducingMultiplier
  exact mul_ne_zero (inducingCharacter_ne_zero s m)
    (Finset.prod_ne_zero_iff.mpr fun i _ => (χ i (m i)).ne_zero)

variable (r t) in
/-- The boundary continuation for the signed two-block intertwining integral. -/
def SegmentPairFlatIntegralAt [MeasurableSpace K] (D : ℂ → ℂ) (π : Blocks K 𝓑)
    (μ : AdditiveHaarMeasure K) : Prop :=
  ∃ c : ℝ, ∀ (f : inducedKFinite π 0) (g : G),
    ∃ H : (Fin 2 → ℂ) → ℂ, Differentiable ℂ H ∧
      ∀ s, c < (s 0 - s 1).re →
        H s = segmentPairRegularizer D r t (s 0 - s 1) *
          ∫ y : InversionCoordinates (blockShape r t) σ → K,
            (changeExponents (blockShape r t) π 0 s f).val
              (inversionIntegralArgument (B := blockShape r t) σ y g)
            ∂(Measure.pi fun _ => μ.measure)

/-- Continuation of the signed integral when the lower block is no larger. -/
def SegmentPairFlatIntegralFor (K : Type) [RCLike K] [MeasurableSpace K] : Prop :=
  ∀ (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ),
    SegmentPairOpenCellContinuationFor r t p q shift D →
    t ≤ r → ∀ (π : Blocks K (blockShape r t)),
      (∀ i (v : (π i).KFinite) g, v.val g =
        (twoBlockDeterminantCharacters (r := r) (t := t) p q i g : ℂ) * v.val 1) →
      ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure],
        SegmentPairFlatIntegralAt r t D π μ

/-- Continuation of the signed integral for the product Haar measure in either block order. -/
def SegmentPairProductFlatIntegralFor (K : Type) [RCLike K] [MeasurableSpace K] : Prop :=
  ∀ (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ),
    SegmentPairProductOpenCellFor r t p q shift D →
    ∀ (π : Blocks K (blockShape r t)),
      (∀ i (v : (π i).KFinite) g, v.val g =
        (twoBlockDeterminantCharacters (r := r) (t := t) p q i g : ℂ) * v.val 1) →
      ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure],
        SegmentPairFlatIntegralAt r t D π μ

set_option maxHeartbeats 2500000 in
private theorem flatIntegral_of_openCell [MeasurableSpace K]
    (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ)
    (π : Blocks K 𝓑)
    (hχ : ∀ i (v : (π i).KFinite) g,
      v.val g = (twoBlockDeterminantCharacters p q i g : ℂ) * v.val 1)
    (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
    (hcont : ∀ (f : inducedKFinite π 0) (g : G),
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
        ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
          H u = segmentPairRegularizer D r t u *
            ∫ X, segmentPairFlatValue π f u (openCellWeyl K r t * openCellUnipotent K r t X * g)
              ∂(rectangularMeasure μ (t + 1) (r + 1))) :
    SegmentPairFlatIntegralAt r t D π μ := by
  refine ⟨((r : ℝ) + (t : ℝ)) / 2 + 1 - shift.re, fun f g => ?_⟩
  obtain ⟨H, hH, hvalue⟩ := hcont f g
  let χ := twoBlockDeterminantCharacters (r := r) (t := t) p q
  let m := (blockShape r t).blockScalarLevi K (swapSigns K t)
  let a (s : Fin 2 → ℂ) := characterInducingMultiplier χ s m
  let b (s : Fin 2 → ℂ) := absDet g ^ s 0
  let u (s : Fin 2 → ℂ) := s 0 - s 1
  have ha : Differentiable ℂ fun s => (a s)⁻¹ :=
    (characterInducingMultiplier_differentiable χ m).inv
      (fun s => characterInducingMultiplier_ne_zero χ s m)
  have hb : Differentiable ℂ b := (differentiable_apply 0).const_cpow (.inl (absDet_ne_zero g))
  have hu : Differentiable ℂ u := (differentiable_apply 0).sub (differentiable_apply 1)
  refine ⟨fun s => (a s)⁻¹ * (b s * H (u s)), ha.mul (hb.mul (hH.comp hu)), fun s hs => ?_⟩
  have hpos : 0 < (segmentPairDeterminantExponent r t (u s + shift)).re := by
    simp only [segmentPairDeterminantExponent, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re, u]
    rw [Complex.sub_re] at hs
    linarith
  let E := inversionRectangle K r t
  let J (y : InversionCoordinates (blockShape r t) σ → K) :=
    (changeExponents (blockShape r t) π 0 s f).val
      (inversionIntegralArgument (B := blockShape r t) σ y g)
  let V (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :=
    segmentPairFlatValue π f (u s) (openCellWeyl K r t * openCellUnipotent K r t X * g)
  have hX (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) : a s * J (E.symm X) = b s * V X := by
    let f' := changeExponents (blockShape r t) π 0 s f
    let z := inversionIntegralArgument (F := K) (B := blockShape r t) σ (E.symm X) g
    have hz : openCellWeyl K r t * openCellUnipotent K r t X * g =
        (blockShape r t).leviEmbedding K m * z := by
      rw [openCellWeyl_eq_signed, openCellUnipotent_eq_inversionRadical]
      change (blockShape r t).leviEmbedding K m * _ * _ * g = (blockShape r t).leviEmbedding K m * z
      simp only [z, inversionIntegralArgument, E, mul_assoc]
    calc
      a s * J (E.symm X) = f'.val ((blockShape r t).leviEmbedding K m * z) :=
        (inducedKFinite_character_covariance (B := blockShape r t) (s := s) χ hχ f' m z).symm
      _ = b s * V X := by
        rw [← hz]
        have h := flatValue_commonExponent π f s (openCellWeyl K r t * openCellUnipotent K r t X * g)
        rw [absDet_openCell] at h
        exact h
  have hI :
      a s * (∫ y, J y ∂(Measure.pi fun _ => μ.measure)) =
        b s * (∫ X, V X ∂(rectangularMeasure μ (t + 1) (r + 1))) := by
    have hE := (measurePreserving_inversionRectangle K r t μ).symm
    rw [← hE.integral_comp' J, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hX)
  change (a s)⁻¹ * (b s * H (u s)) =
    segmentPairRegularizer D r t (u s) * ∫ y, J y ∂(Measure.pi fun _ => μ.measure)
  calc
    _ = (a s)⁻¹ * (segmentPairRegularizer D r t (u s) *
        (b s * ∫ X, V X ∂(rectangularMeasure μ (t + 1) (r + 1)))) := by
      rw [hvalue (u s) hpos]
      change (a s)⁻¹ * (b s * (segmentPairRegularizer D r t (u s) *
        ∫ X, V X ∂(rectangularMeasure μ (t + 1) (r + 1)))) = _
      ring
    _ = _ := by
      rw [← hI, mul_left_comm (segmentPairRegularizer D r t (u s)), ← mul_assoc,
        inv_mul_cancel₀ (characterInducingMultiplier_ne_zero χ s m), one_mul]

theorem segmentPairFlatIntegral [MeasurableSpace K] [MeasurableAdd₂ K] :
    SegmentPairFlatIntegralFor K := by
  intro r t p q shift D hcont hrt π hχ μ hμ
  refine flatIntegral_of_openCell p q shift D π hχ μ fun f g => ?_
  obtain ⟨H, hH, hvalue⟩ := segmentPairFlatSection r t p q shift D hcont hrt π hχ
    (rectangularMeasure μ (t + 1) (r + 1)) g f
  exact ⟨H, hH, fun u hu => (hvalue u hu).2⟩

theorem segmentPairProductFlatIntegral [MeasurableSpace K] :
    SegmentPairProductFlatIntegralFor K := by
  intro r t p q shift D hcont π hχ μ hμ
  refine flatIntegral_of_openCell p q shift D π hχ μ fun f g => ?_
  obtain ⟨H, hH, hvalue⟩ := segmentPairProductFlatSection r t p q shift D hcont π hχ μ g f
  exact ⟨H, hH, fun u hu => (hvalue u hu).2⟩

end Langlands.NormalizedIntertwining.Archimedean
