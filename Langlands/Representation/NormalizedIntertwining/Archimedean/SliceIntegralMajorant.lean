import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHeightGrowth

/-! # Integrable majorants for compact families of Levi slices -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- A continuous section has jointly continuous slices in the base and Levi variables. -/
theorem continuous_slice_eval (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f) :
    Continuous fun p : Langlands.GeneralLinear N F × B.Levi F => slice B s f p.1 p.2 := by
  have hχ : Continuous (inducingCharacter B s : B.Levi F → ℂ) := by
    rw [inducingCharacter_eq_prodFun]
    exact continuous_finsetProd _ fun i _ =>
      (contMDiff_detCharacter (F := F) _ _).continuous.comp (continuous_apply i)
  exact ((hχ.comp continuous_snd).inv₀ (fun p => inducingCharacter_ne_zero s p.2)).mul
    (hf.comp (((B.leviEmbeddingContinuous F).continuous.comp continuous_snd).mul continuous_fst))

private theorem slice_levi_unipotent (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ h, f (u * h) = f h)
    (m q : B.Levi F) {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (k : Langlands.GeneralLinear N F) :
    slice B s f (B.leviEmbedding F m * u * k) q =
      inducingCharacter B s m * slice B s f k (q * m) := by
  let L := B.leviEmbedding F
  have hn := B.levi_conj_mem_unipotentSubgroup F (q * m) hu
  change L (q * m) * u * (L (q * m))⁻¹ ∈ B.unipotentSubgroup F at hn
  have he : L q * (L m * u * k) =
      (L (q * m) * u * (L (q * m))⁻¹) * (L (q * m) * k) := by
    rw [map_mul]
    group
  change (inducingCharacter B s q)⁻¹ * f (L q * (L m * u * k)) =
    inducingCharacter B s m * ((inducingCharacter B s (q * m))⁻¹ * f (L (q * m) * k))
  rw [he, hU _ hn, inducingCharacter_mul]
  field_simp [inducingCharacter_ne_zero s q, inducingCharacter_ne_zero s m]

private theorem norm_inducingCharacter_eq_prod (s : Fin B.length → ℂ) (m : B.Levi F) :
    ‖inducingCharacter B s m‖ =
      ∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
        ((s i).re + blockHalfExponent B.size i) := by
  rw [inducingCharacter, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : (0 : ℝ) < ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.ofReal_re]

section Majorant

variable [MeasurableSpace F] [BorelSpace F]

/-- A bound for the compact slices of a radical-invariant section gives a common integrable
majorant on every compact family of Levi test points in a sufficiently convergent chamber. -/
theorem exists_integrable_slice_majorant (μ : AdditiveHaarMeasure F)
    (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) (d : ℝ) (hd : 0 ≤ d) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, Continuous f →
      (∀ u ∈ B.unipotentSubgroup F, ∀ h, f (u * h) = f h) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ k ∈ unitaryCompact F N, ∀ m,
        ‖slice B s f k m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ d) →
      ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X],
        ∀ {t : X → B.Levi F}, Continuous t → ∀ g : Langlands.GeneralLinear N F,
          ∃ M : (InversionCoordinates B σ → F) → ℝ, Integrable M (Measure.pi fun _ => μ.measure) ∧
            ∀ q x, ‖slice B s f
                ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g) (t q)‖ ≤ M x := by
  obtain ⟨c, hc⟩ := MajorantIntegrability.intertwiningMajorantIntegrabilityFor μ N B σ d
  refine ⟨c, fun s hs f hf hU C hC hb X _ _ _ t ht g => ?_⟩
  let Φ (h : Langlands.GeneralLinear N F) :=
    sSup ((fun q : X => ‖slice B s f h (t q)‖) '' univ)
  have hcont : Continuous fun p : Langlands.GeneralLinear N F × X => ‖slice B s f p.1 (t p.2)‖ :=
    ((continuous_slice_eval s hf).comp (continuous_fst.prodMk (ht.comp continuous_snd))).norm
  have hΦc : Continuous Φ := isCompact_univ.continuous_sSup hcont
  have hle (h : Langlands.GeneralLinear N F) (q : X) : ‖slice B s f h (t q)‖ ≤ Φ h :=
    le_csSup ((isCompact_univ.image (hcont.comp (.prodMk_right h))).bddAbove) ⟨q, mem_univ _, rfl⟩
  have hΦnonneg (h : Langlands.GeneralLinear N F) : 0 ≤ Φ h :=
    (norm_nonneg _).trans (hle h (Classical.choice ‹Nonempty X›))
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ.image (continuous_unitHeight.comp
    ((B.leviEmbeddingContinuous F).continuous.comp ht))).bddAbove
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRbound (q : X) : unitHeight (B.leviEmbedding F (t q)) ≤ R :=
    (hR₀ ⟨q, mem_univ _, rfl⟩).trans (le_max_right _ _)
  let D := 1 + C * R ^ d
  have hD : 0 < D := by dsimp [D]; positivity
  have hΦbound (m : B.Levi F) (u : Langlands.GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F)
      (k : Langlands.GeneralLinear N F) (hk : k ∈ unitaryCompact F N) :
      |Φ (B.leviEmbedding F m * u * k) / D| ≤
        (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
          ((s i).re + blockHalfExponent B.size i)) * unitHeight (B.leviEmbedding F m) ^ d := by
    rw [abs_div, abs_of_nonneg (hΦnonneg _), abs_of_pos hD, div_le_iff₀ hD,
      ← norm_inducingCharacter_eq_prod]
    apply csSup_le ((univ_nonempty : (univ : Set X).Nonempty).image _)
    rintro _ ⟨q, -, rfl⟩
    let H := unitHeight (B.leviEmbedding F m)
    have hH : 0 ≤ H := BlockUniformGrowth.unitHeight_nonneg _
    have hheight : unitHeight (B.leviEmbedding F (t q * m)) ≤ R * H := by
      rw [map_mul]
      exact (unitHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hRbound q) hH)
    change ‖slice B s f (B.leviEmbedding F m * u * k) (t q)‖ ≤ _
    rw [slice_levi_unipotent s hU m (t q) hu k, norm_mul]
    calc
      _ ≤ ‖inducingCharacter B s m‖ * (C * unitHeight (B.leviEmbedding F (t q * m)) ^ d) :=
        mul_le_mul_of_nonneg_left (hb k hk _) (norm_nonneg _)
      _ ≤ ‖inducingCharacter B s m‖ * (C * (R * H) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (BlockUniformGrowth.unitHeight_nonneg _) hheight hd) hC) (norm_nonneg _)
      _ = ‖inducingCharacter B s m‖ * H ^ d * (C * R ^ d) := by
        rw [Real.mul_rpow hR.le hH]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hH _))
  have hI := hc (fun i => (s i).re) hs (fun h => Φ h / D) (hΦc.div_const D) hΦbound g
  refine ⟨(fun x => Φ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)), ?_,
    fun q x => hle _ q⟩
  have hcancel (y : ℝ) : D * (y / D) = y := by field_simp
  simpa only [hcancel] using hI.const_mul D

end Majorant

/-- Joint continuity of a compact family of slices of the inversion integrand. -/
theorem continuous_inversionSlice (s : Fin B.length → ℂ) (σ : Equiv.Perm (Fin B.length))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f)
    {X : Type} [TopologicalSpace X] {t : X → B.Levi F} (ht : Continuous t)
    (g : Langlands.GeneralLinear N F) :
    Continuous fun p : (InversionCoordinates B σ → F) × X =>
      slice B s f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.1 * g) (t p.2) := by
  have hg : Continuous fun x : InversionCoordinates B σ → F =>
      (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g :=
    (continuous_const.mul (continuous_inversionRadical B σ)).mul continuous_const
  let e (p : (InversionCoordinates B σ → F) × X) : Langlands.GeneralLinear N F × B.Levi F :=
    ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.1 * g, t p.2)
  have he : Continuous e := (hg.comp continuous_fst).prodMk (ht.comp continuous_snd)
  change Continuous ((fun p : Langlands.GeneralLinear N F × B.Levi F =>
    slice B s f p.1 p.2) ∘ e)
  exact (continuous_slice_eval s hf).comp he

section CompactTest

variable {Y X : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] {μ : Measure Y}

/-- Integrating a continuous family against a common integrable bound gives a continuous
function of the parameter. -/
theorem continuous_integral_of_slice_bound [FirstCountableTopology X]
    {φ : Y × X → ℂ} (hφ : Continuous φ) {M : Y → ℝ} (hM : Integrable M μ)
    (hb : ∀ q x, ‖φ (x, q)‖ ≤ M x) :
    Continuous fun q => ∫ x, φ (x, q) ∂μ := by
  rw [continuous_iff_continuousAt]
  intro q
  exact tendsto_integral_filter_of_dominated_convergence M
    (Filter.Eventually.of_forall fun p => (hφ.comp (.prodMk_left p)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall (hb p)) hM
    (Filter.Eventually.of_forall fun x => (hφ.comp (.prodMk_right x)).continuousAt)

variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

/-- A compact weighted test can be exchanged with an integral with a common integrable
bound. The compact test of the integrand is also integrable in the outer variable. -/
theorem integral_compactTest_exchange [SecondCountableTopology X] [CompactSpace X]
    [SFinite μ] [IsFiniteMeasure ν] {φ : Y × X → ℂ} (hφ : Continuous φ)
    {M : Y → ℝ} (hM : Integrable M μ) (hb : ∀ q x, ‖φ (x, q)‖ ≤ M x)
    {w : X → ℂ} (hw : Continuous w) :
    Integrable (fun x => ∫ q, w q * φ (x, q) ∂ν) μ ∧
      (∫ q, w q * (∫ x, φ (x, q) ∂μ) ∂ν) = ∫ x, ∫ q, w q * φ (x, q) ∂ν ∂μ := by
  obtain ⟨D, hD⟩ := (isCompact_univ.image hw.norm).bddAbove
  have hI : Integrable (fun p : Y × X => w p.2 * φ p) (μ.prod ν) := by
    refine Integrable.mono' ((hM.const_mul D).comp_fst ν)
      ((hw.comp continuous_snd).mul hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hD ⟨p.2, mem_univ _, rfl⟩) (hb p.2 p.1) (norm_nonneg _)
      ((norm_nonneg _).trans (hD ⟨p.2, mem_univ _, rfl⟩))
  refine ⟨hI.integral_prod_left, ?_⟩
  calc
    _ = ∫ q, ∫ x, w q * φ (x, q) ∂μ ∂ν := by simp_rw [integral_const_mul]
    _ = _ := (integral_integral_swap hI).symm

end CompactTest

end Langlands.NormalizedIntertwining.Archimedean
