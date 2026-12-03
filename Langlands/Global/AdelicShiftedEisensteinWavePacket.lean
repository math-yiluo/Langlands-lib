import Langlands.Global.AdelicEisensteinCompactBounds
import Langlands.Global.AdelicEisensteinLineContinuation
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Global.AdelicParabolicConvolution
import Langlands.Global.AdelicWavePacketRationalInvariance
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Mellin periodization on a shifted Eisenstein contour -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter NumberField MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

universe u

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {n : ℕ}

/-- The inducing function multiplied by the inverse transform of a spectral
coefficient along the shifted contour. -/
def IsIwasawaCompact.mellinWeightedSection (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (σ : ComplexCharacterParameter F P)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) (g : AdelicGroupPoints F G) : ℂ :=
  hK.parameterTwist φ σ g *
    ∫ t, b t * hK.heightPower (imaginaryParameter F P (e t)) g ∂dτ

/-- A packet formed with the defining Eisenstein series on the contour through
`σ` in the imaginary directions of `e`. -/
def IsIwasawaCompact.shiftedEisensteinWavePacket (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (σ : ComplexCharacterParameter F P)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) (g : AdelicGroupPoints F G) : ℂ :=
  ∫ t, b t * hK.eisensteinSeries φ (σ + imaginaryParameter F P (e t)) g ∂dτ

private theorem continuous_imaginary_heightPower (hK : IsIwasawaCompact p K)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) :
    Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      hK.heightPower (imaginaryParameter F P (e z.1)) z.2 := by
  classical
  let L := (imaginaryParameter F P).comp e
  let b (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have expand (t : Fin n → ℝ) : t = ∑ i, t i • b i := by
    have hsingle (i : Fin n) : t i • b i = Pi.single i (t i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp [b]
      · simp [b, Pi.single_eq_of_ne h]
    simp only [hsingle]
    ext j
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  have he (t : Fin n → ℝ) (x : AdelicGroupPoints F G) :
      complexParameterPairing F P (L t) (hK.height x) =
        ∑ i, t i • complexParameterPairing F P (L (b i)) (hK.height x) := by
    let M : (Fin n → ℝ) →ₗ[ℝ] ℂ :=
      ((LinearMap.applyₗ (R := ℝ) (M₂ := ℂ) (hK.height x)).comp
        ((complexParameterPairing F P).restrictScalars ℝ)).comp L
    change M t = ∑ i, t i • M (b i)
    conv_lhs => rw [expand t]
    simp only [map_sum, map_smul]
  have hsum : Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      ∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul
        ((continuous_complexParameterPairing_apply (L (b i))).comp
          (hK.continuous_height.comp continuous_snd))
  change Continuous (fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2)))
  rw [show (fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2))) =
    (fun z => Complex.exp (∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2)))
    from funext fun z => congrArg Complex.exp (he z.1 z.2)]
  exact Complex.continuous_exp.comp hsum

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
private theorem norm_imaginary_heightPower (hK : IsIwasawaCompact p K)
    (ξ : RealCharacterParameter F P) (g : AdelicGroupPoints F G) :
    ‖hK.heightPower (imaginaryParameter F P ξ) g‖ = 1 := by
  rw [hK.norm_heightPower, EisensteinLine.parameterRealPart_imaginaryParameter']
  simp

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
private theorem eisensteinTerm_alongShift (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (σ : ComplexCharacterParameter F P)
    (ξ : RealCharacterParameter F P) (g : AdelicGroupPoints F G)
    (a : ParabolicRationalCosets F p) :
    hK.eisensteinTerm φ (σ + imaginaryParameter F P ξ) g a = hK.eisensteinTerm φ σ g a *
      hK.heightPower (imaginaryParameter F P ξ)
        (((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * g) := by
  simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist,
    hK.heightPower_add', mul_assoc]

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A summable majorant for the real parameter bounds the whole defining
Eisenstein series on its imaginary translate at that group point. -/
theorem IsIwasawaCompact.norm_eisensteinSeries_alongShift_le (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (σ : ComplexCharacterParameter F P)
    (ξ : RealCharacterParameter F P) (g : AdelicGroupPoints F G)
    {u : ParabolicRationalCosets F p → ℝ} (hu : Summable u)
    (hbound : ∀ a, ‖hK.eisensteinTerm φ σ g a‖ ≤ u a) :
    ‖hK.eisensteinSeries φ (σ + imaginaryParameter F P ξ) g‖ ≤ ∑' a, u a := by
  have h (a : ParabolicRationalCosets F p) :
      ‖hK.eisensteinTerm φ (σ + imaginaryParameter F P ξ) g a‖ ≤ u a := by
    rw [eisensteinTerm_alongShift hK, norm_mul, norm_imaginary_heightPower, mul_one]
    exact hbound a
  have hs : Summable (fun a => ‖hK.eisensteinTerm φ (σ + imaginaryParameter F P ξ) g a‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hu)

/-- On a shift with summable majorants over compact group sets, the defining
Eisenstein series is jointly continuous in the imaginary parameter and the
adelic argument. The real-shift majorant also bounds the terms over the
whole imaginary translate. -/
theorem IsIwasawaCompact.continuous_eisensteinSeries_alongShift [LocallyOfFiniteType G.X.hom]
    (hK : IsIwasawaCompact p K) (φ : AdelicGroupPoints F G → ℂ) (hφ : Continuous φ)
    (σ : ComplexCharacterParameter F P) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (hmajorant : ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
        ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ σ g a‖ ≤ u a) :
    Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      hK.eisensteinSeries φ (σ + imaginaryParameter F P (e z.1)) z.2 := by
  let term (a : ParabolicRationalCosets F p) (z : (Fin n → ℝ) × AdelicGroupPoints F G) :=
    hK.eisensteinTerm φ (σ + imaginaryParameter F P (e z.1)) z.2 a
  have hterm (a : ParabolicRationalCosets F p) (z : (Fin n → ℝ) × AdelicGroupPoints F G) :
      term a z = hK.eisensteinTerm φ σ z.2 a *
        hK.heightPower (imaginaryParameter F P (e z.1))
          (((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * z.2) :=
    eisensteinTerm_alongShift hK φ σ (e z.1) z.2 a
  have hct (a : ParabolicRationalCosets F p) : Continuous (term a) := by
    rw [show term a = fun z => hK.eisensteinTerm φ σ z.2 a *
      hK.heightPower (imaginaryParameter F P (e z.1))
        (((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * z.2)
      from funext (hterm a)]
    have harg : Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
        ((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * z.2 :=
      continuous_const.mul continuous_snd
    exact ((hK.continuous_parameterTwist hφ σ).comp harg).mul
      ((continuous_imaginary_heightPower hK e).comp (continuous_fst.prodMk harg))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds z.2
  obtain ⟨u, hsu, hu⟩ := hmajorant C hC
  have hn : Prod.snd ⁻¹' C ∈ 𝓝 z := continuous_snd.continuousAt.preimage_mem_nhds hCn
  have hsum : ContinuousOn (fun z => ∑' a, term a z) (Prod.snd ⁻¹' C) := by
    refine continuousOn_tsum (fun a => (hct a).continuousOn) hsu fun a x hx => ?_
    simpa only [hterm, norm_mul, norm_imaginary_heightPower, mul_one] using hu a x.2 hx
  exact hsum.continuousAt hn

/-- A continuous inducing function gives a continuous Mellin-weighted section,
by dominated convergence using the unit norm of the imaginary phase. -/
theorem IsIwasawaCompact.continuous_mellinWeightedSection [LocallyOfFiniteType G.X.hom]
    (hK : IsIwasawaCompact p K) (φ : AdelicGroupPoints F G → ℂ) (hφ : Continuous φ)
    (σ : ComplexCharacterParameter F P) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) (hb : Integrable b dτ) :
    Continuous (hK.mellinWeightedSection φ σ e dτ b) := by
  refine (hK.continuous_parameterTwist hφ σ).mul ?_
  refine continuous_iff_continuousAt.mpr fun g => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖b t‖) ?_ ?_ hb.norm ?_
  · exact Eventually.of_forall fun x => hb.1.mul
      ((continuous_imaginary_heightPower hK e).comp
        (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun t => by
      simp [norm_imaginary_heightPower]
  · exact Eventually.of_forall fun t =>
      ((hK.continuous_heightPower (imaginaryParameter F P (e t))).const_mul (b t)).continuousAt

open Langlands.Automorphic.GroupSchemeFunctions in
/-- The imaginary spectral averaging preserves the left invariance of the
inducing section. -/
theorem IsIwasawaCompact.mellinWeightedSection_isLeftInvariantUnder_parabolicQuotient
    (hK : IsIwasawaCompact p K) {U M : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ P) (l : M ⟶ P) (hU : IsUnipotent U)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (σ : ComplexCharacterParameter F P) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) :
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l)
      (hK.mellinWeightedSection φ σ e dτ b) := by
  intro x hx g
  unfold IsIwasawaCompact.mellinWeightedSection
  rw [hK.parameterTwist_isLeftInvariantUnder_parabolicQuotient iU l hU σ hφ x hx g]
  congr 1
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  rw [hK.heightPower_isLeftInvariantUnder_parabolicQuotient iU l hU
    (imaginaryParameter F P (e t)) x hx g]

/-- Wherever the defining Eisenstein terms are absolutely summable on the
real contour and the spectral coefficient is integrable, the shifted packet
is the periodization of the Mellin-weighted inducing section. -/
theorem IsIwasawaCompact.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection
    [Countable (ParabolicRationalCosets F p)] (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (σ : ComplexCharacterParameter F P)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) (hb : Integrable b dτ)
    (g : AdelicGroupPoints F G) (hg : Summable (fun a => ‖hK.eisensteinTerm φ σ g a‖)) :
    hK.shiftedEisensteinWavePacket φ σ e dτ b g =
      ∑' a : ParabolicRationalCosets F p,
        hK.mellinWeightedSection φ σ e dτ b
          (((Quotient.out a : rationalSubgroup F G) : AdelicGroupPoints F G) * g) := by
  let x (a : ParabolicRationalCosets F p) : AdelicGroupPoints F G :=
    ((Quotient.out a : rationalSubgroup F G) : AdelicGroupPoints F G) * g
  let C (a : ParabolicRationalCosets F p) := hK.eisensteinTerm φ σ g a
  let phase (a : ParabolicRationalCosets F p) (t : Fin n → ℝ) :=
    hK.heightPower (imaginaryParameter F P (e t)) (x a)
  have hphase (a : ParabolicRationalCosets F p) : Continuous (phase a) :=
    (continuous_imaginary_heightPower hK e).comp (continuous_id.prodMk continuous_const)
  have hphaseNorm (a : ParabolicRationalCosets F p) (t : Fin n → ℝ) : ‖phase a t‖ = 1 :=
    norm_imaginary_heightPower hK (e t) (x a)
  have hterm (a : ParabolicRationalCosets F p) (t : Fin n → ℝ) :
      hK.eisensteinTerm φ (σ + imaginaryParameter F P (e t)) g a = C a * phase a t :=
    eisensteinTerm_alongShift hK φ σ (e t) g a
  let M (a : ParabolicRationalCosets F p) (t : Fin n → ℝ) := C a * (b t * phase a t)
  have hnorm (a : ParabolicRationalCosets F p) (t : Fin n → ℝ) :
      ‖M a t‖ = ‖C a‖ * ‖b t‖ := by
    simp [M, hphaseNorm]
  have hint (a : ParabolicRationalCosets F p) : Integrable (M a) dτ :=
    (hb.norm.const_mul ‖C a‖).mono'
      (aestronglyMeasurable_const.mul (hb.1.mul (hphase a).measurable.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t => (hnorm a t).le)
  have hnormIntegral (a : ParabolicRationalCosets F p) :
      (∫ t, ‖M a t‖ ∂dτ) = ‖C a‖ * ∫ t, ‖b t‖ ∂dτ := by
    simp_rw [hnorm, integral_const_mul]
  have hs : Summable (fun a => ∫ t, ‖M a t‖ ∂dτ) := by
    simp_rw [hnormIntegral]
    exact hg.mul_right _
  unfold IsIwasawaCompact.shiftedEisensteinWavePacket
  calc
    _ = ∫ t, ∑' a, M a t ∂dτ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      unfold IsIwasawaCompact.eisensteinSeries
      rw [← tsum_mul_left]
      apply tsum_congr
      intro a
      rw [hterm, mul_left_comm]
    _ = ∑' a, (∫ t, M a t ∂dτ) := (integral_tsum_of_summable_integral_norm hint hs).symm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [show (∫ t, M a t ∂dτ) = C a * ∫ t, b t * phase a t ∂dτ from integral_const_mul _ _]
      rfl

/-- Compact-uniform summable majorants for the Eisenstein terms at the base
of the contour imply continuity of the shifted packet. -/
theorem IsIwasawaCompact.continuous_shiftedEisensteinWavePacket
    [LocallyOfFiniteType G.X.hom] [Countable (ParabolicRationalCosets F p)]
    (hK : IsIwasawaCompact p K) (φ : AdelicGroupPoints F G → ℂ) (hφ : Continuous φ)
    (σ : ComplexCharacterParameter F P) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) (hb : Integrable b dτ)
    (hmajorant : ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
        ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ σ g a‖ ≤ u a) :
    Continuous (hK.shiftedEisensteinWavePacket φ σ e dτ b) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds g
  obtain ⟨u, hsu, hu⟩ := hmajorant C hC
  let c := ∫ t, ‖b t‖ ∂dτ
  let f := hK.mellinWeightedSection φ σ e dτ b
  have hf : Continuous f := hK.continuous_mellinWeightedSection φ hφ σ e dτ b hb
  let term (a : ParabolicRationalCosets F p) (x : AdelicGroupPoints F G) :=
    f (((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x)
  have hbound (a : ParabolicRationalCosets F p) (x : AdelicGroupPoints F G) (hx : x ∈ C) :
      ‖term a x‖ ≤ u a * c := by
    let y := ((a.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x
    have hI : ‖∫ t, b t * hK.heightPower (imaginaryParameter F P (e t)) y ∂dτ‖ ≤ c := by
      calc
        _ ≤ ∫ t, ‖b t * hK.heightPower (imaginaryParameter F P (e t)) y‖ ∂dτ :=
          norm_integral_le_integral_norm _
        _ = c := by simp [c, norm_imaginary_heightPower]
    change ‖hK.eisensteinTerm φ σ x a *
      ∫ t, b t * hK.heightPower (imaginaryParameter F P (e t)) y ∂dτ‖ ≤ u a * c
    rw [norm_mul]
    exact mul_le_mul (hu a x hx) hI (norm_nonneg _)
      ((norm_nonneg _).trans (hu a x hx))
  have hsum : ContinuousOn (fun x => ∑' a, term a x) C :=
    continuousOn_tsum (fun _ => (hf.comp (continuous_const.mul continuous_id)).continuousOn)
      (hsu.mul_right c) hbound
  refine ((hsum g (mem_of_mem_nhds hCn)).continuousAt hCn).congr ?_
  filter_upwards [hCn] with x hx
  exact (hK.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection φ σ e dτ b hb x
    (hsu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hu a x hx))).symm

open Langlands.Automorphic.GroupSchemeFunctions in
/-- The shifted wave packet is left invariant by the rational points when
formed from an inducing function with the usual parabolic left invariance. -/
theorem IsIwasawaCompact.shiftedEisensteinWavePacket_leftRationalInvariant
    (hK : IsIwasawaCompact p K) {U M : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ P) (l : M ⟶ P) {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (σ : ComplexCharacterParameter F P) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) :
    IsLeftInvariantUnder F G (rationalSubgroup F G)
      (hK.shiftedEisensteinWavePacket φ σ e dτ b) := by
  intro r hr g
  unfold IsIwasawaCompact.shiftedEisensteinWavePacket
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [Langlands.Global.eisensteinSeries_leftRationalInvariant hK hφ hU hl
    (σ + imaginaryParameter F P (e t)) r hr g]

end Langlands.Global.AdelicGroupPoints
