import Langlands.Representation.RealReductive.CompactCentralizerLengthProof
import Langlands.Representation.RealReductive.EllipticConjugationBound
import Langlands.Representation.RealReductive.EllipticOrbitalTemperedStatement
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # Uniform elliptic temperedness from a compact average -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace EllipticConjugation

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

private theorem length_eq (hR : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hR).cartanLength g = R.cartanLength (g : G) := by
  obtain ⟨e, he⟩ := (cartanDecomposition A R.zeroGroup (R.zeroReductive hR)).1
  obtain ⟨⟨k, X⟩, rfl⟩ := e.surjective g
  let k' : R.maximalCompact := ⟨(k.val : G), by
    exact (show (R.zeroReductive hR).maximalCompact ≤ R.maximalCompact.subgroupOf R.zeroGroup
      from (R.zeroReductive_maximalCompact hR).le) k.property⟩
  let X' : R.pSpace := ⟨R.zeroLieInclusion hR X, X.property⟩
  rw [he]
  have heq : (((R.zeroReductive hR).cartanMap (k, X)) : G) = R.cartanMap (k', X') := by
    rw [cartanMap_apply, cartanMap_apply, Subgroup.coe_mul, R.coe_exp_zeroReductive]
  rw [heq, cartanLength_cartanMap, cartanLength_cartanMap]
  rfl

private theorem compact_centralizer {y : R.zeroGroup} (hy : R.IsEllipticRegular (y : G)) :
    IsCompact (Subgroup.centralizer ({y} : Set R.zeroGroup) : Set R.zeroGroup) := by
  have heq : (Subgroup.centralizer ({y} : Set R.zeroGroup) : Set R.zeroGroup) =
      (fun z : R.zeroGroup => (z : G)) ⁻¹' (↑(Subgroup.centralizer ({(y : G)} : Set G) ⊓
        R.zeroGroup : Subgroup G) : Set G) := by
    ext z
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff, z.property, and_true]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [heq]
  exact R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage hy.2

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

private theorem lintegral_product (d : R.IwasawaCoordinates) (x y : G) :
    ∫⁻ k : K, ENNReal.ofReal (sphericalXi d (x * (k : G) * y)) ∂dk =
      ENNReal.ofReal (sphericalXi d x * sphericalXi d y) := by
  have hf : Continuous (fun k : K => sphericalXi d (x * (k : G) * y)) :=
    (continuous_sphericalXi d).comp ((continuous_const.mul continuous_subtype_val).mul_const y)
  rw [← integral_sphericalXi_mul_compact_mul]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => (sphericalXi_pos d _).le)).symm

private theorem lintegral_compact_conj (hR : R.IsInnerType) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {T : Set R.zeroGroup} (hT : IsCompact T) :
    ∃ B : ℝ≥0, ∀ x : R.zeroGroup,
      (∫⁻ g in T, ENNReal.ofReal (sphericalXi d ↑(x⁻¹ * g * x)) ∂μ) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal (sphericalXi d (x : G) ^ 2) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let ι : K → R.zeroGroup := fun k => ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let U := (Set.range ι)⁻¹ * T
  have hU : IsCompact U := (isCompact_range hι).inv.mul hT
  obtain ⟨C, hC, hbound⟩ := hasCompactTranslateBounds_sphericalWeight hR d (r := 0) le_rfl
    (hU.image (continuous_subtype_val : Continuous (fun z : R.zeroGroup => (z : G))))
    (isCompact_singleton (x := (1 : G)))
  have hXi (g : R.zeroGroup) (hg : g ∈ U) (x : G) :
      sphericalXi d ((g : G) * x) ≤ C * sphericalXi d x := by
    simpa using (hbound (mem_image_of_mem _ hg) (mem_singleton (1 : G)) x).1
  refine ⟨C.toNNReal * (μ U).toNNReal, fun x => ?_⟩
  let F (g : R.zeroGroup) := ENNReal.ofReal (sphericalXi d ↑(x⁻¹ * g * x))
  have havg (k : K) : (∫⁻ g in T, F g ∂μ) ≤ ∫⁻ g in U, F (ι k * g) ∂μ := by
    rw [← lintegral_indicator hT.measurableSet, ← lintegral_indicator hU.measurableSet,
      ← lintegral_mul_left_eq_self (T.indicator F) (ι k)]
    apply lintegral_mono
    intro g
    by_cases h : ι k * g ∈ T
    · have hg : g ∈ U := ⟨(ι k)⁻¹, inv_mem_inv.mpr (mem_range_self k), ι k * g, h,
        inv_mul_cancel_left _ _⟩
      simp only [indicator_of_mem h, indicator_of_mem hg, le_refl]
    · simp [indicator_of_notMem h]
  have hcont : Continuous (fun p : K × R.zeroGroup => F (ι p.1 * p.2)) := by
    apply ENNReal.continuous_ofReal.comp
    exact (continuous_sphericalXi d).comp (continuous_subtype_val.comp
      ((continuous_const.mul ((hι.comp continuous_fst).mul continuous_snd)).mul_const x))
  calc
    (∫⁻ g in T, F g ∂μ) = ∫⁻ _ : K, (∫⁻ g in T, F g ∂μ) ∂dk := by simp
    _ ≤ ∫⁻ k : K, ∫⁻ g in U, F (ι k * g) ∂μ ∂dk := lintegral_mono havg
    _ = ∫⁻ g in U, ∫⁻ k : K, F (ι k * g) ∂dk ∂μ := lintegral_lintegral_swap hcont.aemeasurable
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal (C * sphericalXi d (x : G) ^ 2) ∂μ := by
      apply setLIntegral_mono' hU.measurableSet
      intro g hg
      have heq (k : K) : F (ι k * g) = ENNReal.ofReal
          (sphericalXi d ((x : G)⁻¹ * (k : G) * ((g : G) * (x : G)))) := by
        simp only [F, ι, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      simp_rw [heq]
      rw [lintegral_product, R.sphericalXi_inversion hR]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (hXi g hg (x : G)) (sphericalXi_pos d _).le).trans_eq
        (by ring)
    _ = _ := by
      rw [setLIntegral_const, ENNReal.ofReal_mul (zero_le_one.trans hC), ENNReal.coe_mul,
        ENNReal.coe_toNNReal hU.measure_lt_top.ne, ENNReal.ofReal]
      ac_rfl

private theorem test_le_weight (d : R.IwasawaCoordinates) {s : ℝ} (hs : 0 ≤ s)
    {f : R.zeroGroup → ℝ} (hf : ∀ g, 0 ≤ f g) (hfS : schwartzSpace d (fun g => (f g : ℂ)))
    (g : R.zeroGroup) :
    ENNReal.ofReal (f g) ≤ schwartzDerivativeSeminorm d [] [] s (fun g => (f g : ℂ)) *
      (ENNReal.ofReal (sphericalXi d (g : G)) * ENNReal.ofReal ((1 + R.cartanLength (g : G)) ^ (-s))) := by
  have hfin := (hfS.2 [] [] s hs).ne
  have hb : ‖(f g : ℂ)‖ ≤ (schwartzDerivativeSeminorm d [] [] s (fun g => (f g : ℂ))).toReal *
      (sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-s)) :=
    HarishChandraSchwartz.norm_le_of_nu
      (fun z : R.zeroGroup => sphericalXi_pos d (z : G))
      (fun z : R.zeroGroup => R.cartanLength_nonneg (z : G)) hfin g
  rw [Complex.norm_real, Real.norm_of_nonneg (hf g)] at hb
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_mul (sphericalXi_pos d _).le] using ENNReal.ofReal_le_ofReal hb

end EllipticConjugation

open EllipticConjugation

/-- A single order-zero seminorm controls the nonnegative elliptic conjugation integrals
uniformly on each compact subset of the elliptic regular locus. -/
theorem ellipticOrbitalTempered (R : RealReductiveGroup A G) :
    EllipticOrbitalTemperedStatement R := by
  intro hR d μ hμ
  obtain ⟨r, hr⟩ := xiSquareWeightIntegrable (R := R) d μ hμ
  let s := max 0 r
  have hs : 0 ≤ s := le_max_left _ _
  have hi := hr s (le_max_right _ _)
  let W (x : R.zeroGroup) := ENNReal.ofReal ((1 + R.cartanLength (x : G)) ^ (-s))
  let Q (x : R.zeroGroup) := ENNReal.ofReal (sphericalXi d (x : G) ^ 2) * W x
  have hQ : (∫⁻ x, Q x ∂μ) ≠ ⊤ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
        (add_nonneg zero_le_one (R.cartanLength_nonneg _)) _))).mpr hi
    simpa only [Q, W, ENNReal.ofReal_mul (sq_nonneg _)] using h
  refine ⟨1, fun _ => [], fun _ => [], fun _ => s, ?_⟩
  intro C hC hcomp
  obtain ⟨T, hT, B, hB⟩ := orbital_bound (R.zeroReductive hR) μ
    (compactCentralizerLength (R.zeroReductive hR)) C hcomp
    (fun _ hy => compact_centralizer (hC hy)) s hs
  obtain ⟨D, hD⟩ := lintegral_compact_conj hR d μ hT
  let w (g : R.zeroGroup) := ENNReal.ofReal (sphericalXi d (g : G))
  have hw : Measurable w :=
    ((continuous_sphericalXi d).comp continuous_subtype_val).measurable.ennreal_ofReal
  have hwK (g : R.zeroGroup) (k : R.zeroGroup) (hk : k ∈ (R.zeroReductive hR).maximalCompact) :
      w (g * k) = w g := by
    rw [R.zeroReductive_maximalCompact hR] at hk
    exact congrArg ENNReal.ofReal (sphericalXi_mul_compact d (g : G) ⟨k, hk⟩)
  have havg : (∫⁻ x, (∫⁻ g in T, w (x⁻¹ * g * x) ∂μ) * W x ∂μ) ≤
      (D : ℝ≥0∞) * ∫⁻ x, Q x ∂μ := by
    rw [← lintegral_const_mul' _ Q ENNReal.coe_ne_top]
    apply lintegral_mono
    intro x
    exact (mul_le_mul_left (hD x) (W x)).trans_eq (mul_assoc _ _ _)
  refine ⟨B * (D * (∫⁻ x, Q x ∂μ).toNNReal), fun y hy f hf _ hfS => ?_⟩
  have hyB := hB y hy w hw hwK
  simp_rw [length_eq hR] at hyB
  let p := schwartzDerivativeSeminorm d [] [] s (fun g => (f g : ℂ))
  have hp : p ≠ ⊤ := (hfS.2 [] [] s hs).ne
  calc
    _ ≤ ∫⁻ x, p * (w (x⁻¹ * y * x) * W (x⁻¹ * y * x)) ∂μ :=
      lintegral_mono fun _ => test_le_weight d hs hf hfS _
    _ = p * ∫⁻ x, w (x⁻¹ * y * x) * W (x⁻¹ * y * x) ∂μ := lintegral_const_mul' _ _ hp
    _ ≤ p * ((B : ℝ≥0∞) * ((D : ℝ≥0∞) * ∫⁻ x, Q x ∂μ)) :=
      mul_le_mul_right (hyB.trans (mul_le_mul_right havg _)) _
    _ = _ := by
      simp only [Fin.sum_univ_one, ENNReal.coe_mul, ENNReal.coe_toNNReal hQ, p]
      exact mul_comm _ _

end Langlands.RealReductive
