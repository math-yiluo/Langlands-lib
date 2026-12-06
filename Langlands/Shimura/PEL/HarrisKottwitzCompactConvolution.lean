import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth bumps and compact convolution on the norm-one section -/

noncomputable section

open Filter MeasureTheory Set Topology
open ContinuousLinearMap Langlands.Archimedean Langlands.CompactRepresentativeWeights
open scoped ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe w

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  [Module.Finite ℚ A]

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

local instance instConvolutionAlgebraTopology : TopologicalSpace B := moduleTopology ℝ B
local instance instConvolutionTopologicalRing : IsTopologicalRing B :=
  IsModuleTopology.isTopologicalRing ℝ B
local instance instConvolutionContinuousSMul : ContinuousSMul ℝ B :=
  ModuleTopology.continuousSMul ℝ B

omit [Module.Finite ℚ A] in
private theorem continuous_realElement : Continuous (fun g : G => g.realElement) :=
  Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)

omit [Module.Finite ℚ A] in
/-- Linear coordinates of the underlying algebra element are continuous on the real group. -/
theorem continuous_realPoint_coordinates {d : ℕ} (b : B ≃ₗ[ℝ] (Fin d → ℝ)) :
    Continuous (fun g : G => b g.realElement) :=
  (IsModuleTopology.continuous_of_linearMap b.toLinearMap).comp (continuous_realElement σ)

private theorem isEmbedding_normOne_realElement
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1) :
    IsEmbedding (fun g : G₁ => g.val.realElement) := by
  let τ := σ.baseChange ℝ
  let m (x : B) : ℝ := ℓ (x * τ x)
  have hτ : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.linear
  have hm : Continuous m :=
    (IsModuleTopology.continuous_of_linearMap ℓ).comp (continuous_id.mul hτ)
  have hsim (g : G) : g.realElement * τ g.realElement = algebraMap ℝ B (multiplier σ g : ℝ) :=
    (τ.mem_similitudes_iff g.val).mp g.property
  have hmval (g : G) : m g.realElement = (multiplier σ g : ℝ) := by
    change ℓ (g.realElement * τ g.realElement) = _
    rw [hsim, Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  have hsquare (g : G₁) : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) (show multiplier σ g.val ^ 2 = 1 from g.property)
  have hinv (g : G₁) : ((multiplier σ g.val)⁻¹ : ℝˣ) = multiplier σ g.val :=
    inv_eq_of_mul_eq_one_right
      (by simpa only [pow_two] using (show multiplier σ g.val ^ 2 = 1 from g.property))
  have hcoordInv (g : G₁) :
      (g.val⁻¹).realElement = (multiplier σ g.val : ℝ) • τ g.val.realElement := by
    let c : ℝ := (multiplier σ g.val : ℝ)
    have hprod : (g.val⁻¹).realElement * g.val.realElement = 1 := by
      rw [← AlgebraInvolution.Points.realElement_mul, inv_mul_cancel]
      rfl
    calc
      (g.val⁻¹).realElement = c • (c • (g.val⁻¹).realElement) := by
        rw [smul_smul, ← pow_two, hsquare g, one_smul]
      _ = c • ((g.val⁻¹).realElement * (g.val.realElement * τ g.val.realElement)) := by
        rw [hsim, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      _ = c • τ g.val.realElement := by rw [← mul_assoc, hprod, one_mul]
  let reconstruct (x : B) : (B × Bᵐᵒᵖ) × (ℝ × ℝᵐᵒᵖ) :=
    ((x, MulOpposite.op (m x • τ x)), (m x, MulOpposite.op (m x)))
  have hrec : Continuous reconstruct :=
    (continuous_id.prodMk (MulOpposite.continuous_op.comp (hm.smul hτ))).prodMk
      (hm.prodMk (MulOpposite.continuous_op.comp hm))
  apply IsEmbedding.of_comp ((continuous_realElement σ).comp continuous_subtype_val) hrec
  have he : IsEmbedding (fun g : G₁ =>
      Prod.map (Units.embedProduct B) (Units.embedProduct ℝ) g.val.val) :=
    (Units.isEmbedding_embedProduct.prodMap Units.isEmbedding_embedProduct).comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  convert he using 1
  funext g
  change reconstruct g.val.realElement =
    ((g.val.realElement, MulOpposite.op (g.val⁻¹).realElement),
      ((multiplier σ g.val : ℝ), MulOpposite.op (((multiplier σ g.val)⁻¹ : ℝˣ) : ℝ)))
  rw [hcoordInv, hinv]
  simp only [reconstruct, hmval]

/-- A neighbourhood in the norm-one group admits a nonnegative smooth ambient bump whose
restriction takes value one at the given point and has compact support in that neighbourhood. -/
theorem exists_normOne_coordinates_bump {d : ℕ} (b : B ≃ₗ[ℝ] (Fin d → ℝ))
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1) (g₀ : G₁) {s : Set G₁} (hs : s ∈ 𝓝 g₀) :
    ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, 0 ≤ φ y) ∧
      φ (b g₀.val.realElement) = 1 ∧ HasCompactSupport (fun g : G₁ => φ (b g.val.realElement)) ∧
      tsupport (fun g : G₁ => φ (b g.val.realElement)) ⊆ s := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let e (g : G₁) := b g.val.realElement
  have hb : IsEmbedding b :=
    b.left_inv.isEmbedding (IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap b.toLinearMap)
  have he : IsEmbedding e := hb.comp (isEmbedding_normOne_realElement σ ℓ hℓ)
  obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds g₀
  have hns := inter_mem hs hK₀
  rw [he.isInducing.nhds_eq_comap g₀] at hns
  obtain ⟨U, hU, hpre⟩ := Filter.mem_comap.mp hns
  obtain ⟨φ, hφU, _, hφ, hφpos, hφ₀⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hsub : tsupport (φ ∘ e) ⊆ s ∩ K :=
    (tsupport_comp_subset_preimage φ he.continuous).trans ((preimage_mono hφU).trans hpre)
  exact ⟨φ, hφ, fun y => (hφpos ⟨y, rfl⟩).1, hφ₀,
    hK.of_isClosed_subset (isClosed_tsupport _) (hsub.trans inter_subset_right),
    hsub.trans inter_subset_left⟩

section Convolution

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  (ν : Measure K) (ι : K →* normOne σ)

omit [Module.Finite ℚ A] in
/-- The left convolution of a section function against a compactly parametrized weight. -/
def compactLeftConvolution (a : C(K, ℂ)) (f : G₁ → ℂ) (g : G₁) : ℂ :=
  ∫ k, a k * f ((ι k)⁻¹ * g) ∂ν

variable [CompactSpace K]

/-- The section support of the convolution lies in the product of the compact parameter
image with the support of the original section function. -/
theorem hasCompactSupport_compactLeftConvolution (hι : Continuous ι)
    (a : C(K, ℂ)) {f : G₁ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (compactLeftConvolution σ ν ι a f) := by
  let : T2Space G₁ := t2Space_normOne σ
  let M := (fun p : K × G₁ => ι p.1 * p.2) '' (univ ×ˢ tsupport f)
  have hM : IsCompact M := (isCompact_univ.prod hf).image ((hι.comp continuous_fst).mul continuous_snd)
  refine HasCompactSupport.intro hM fun g hg => ?_
  have hz (k : K) : f ((ι k)⁻¹ * g) = 0 := by
    by_contra h
    exact hg ⟨(k, (ι k)⁻¹ * g), ⟨mem_univ _, subset_tsupport _ h⟩, by simp⟩
  simp [compactLeftConvolution, hz]

/-- Averaging an ambient smooth function over the compact parameter gives a smooth
function on the norm-one group. In any coordinates the parameter acts by a linear map. -/
theorem isSmoothOnNormOne_compactLeftConvolution [T2Space K] [BorelSpace K]
    [IsFiniteMeasure ν] (hι : Continuous ι) (a : C(K, ℂ)) {d : ℕ}
    (b : B ≃ₗ[ℝ] (Fin d → ℝ)) {φ : (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothOnNormOne σ
      (compactLeftConvolution σ ν ι a (fun g : G₁ => φ (b g.val.realElement))) := by
  intro e c g₀
  let x (k : K) : B := ((ι k)⁻¹).val.realElement
  have hx : Continuous x := (continuous_realElement σ).comp (continuous_subtype_val.comp hι.inv)
  let L (k : K) : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ((b.toLinearMap.comp (LinearMap.mulLeft ℝ (x k))).comp c.symm.toLinearMap).toContinuousLinearMap
  have hLval (k : K) (y : Fin e → ℝ) : L k y = b (x k * c.symm y) := rfl
  have hL : Continuous L := continuous_clm_apply.mpr fun y => by
    simp only [hLval]
    exact (IsModuleTopology.continuous_of_linearMap b.toLinearMap).comp (hx.mul continuous_const)
  refine ⟨univ, fun y => ∫ k, a k * φ (L k y) ∂ν, isOpen_univ, mem_univ _, ?_, ?_⟩
  · simpa only [setIntegral_univ] using
      (Langlands.Analysis.compactLinearParameterIntegral K (Fin e → ℝ) (Fin d → ℝ) ν
        univ isCompact_univ univ isOpen_univ univ isOpen_univ a a.continuous L hL φ hφ.contDiffOn
        (fun _ _ _ _ => mem_univ _)).1
  · intro g _
    simp only [compactLeftConvolution, hLval, LinearEquiv.symm_apply_apply]
    rfl

variable [BorelSpace K] [IsFiniteMeasure ν]

/-- Convolution with a fixed continuous section function is linear in the compact weight. -/
def compactLeftConvolutionLinear (hι : Continuous ι) (f : G₁ → ℂ) (hf : Continuous f) :
    C(K, ℂ) →ₗ[ℂ] (G₁ → ℂ) where
  toFun a := compactLeftConvolution σ ν ι a f
  map_add' a b := by
    funext g
    have hi (c : C(K, ℂ)) : Integrable (fun k => c k * f ((ι k)⁻¹ * g)) ν :=
      (c.continuous.mul (hf.comp (hι.inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [compactLeftConvolution, Pi.add_apply, ContinuousMap.add_apply, add_mul]
    rw [integral_add (hi a) (hi b)]
  map_smul' c a := by
    funext g
    simp only [compactLeftConvolution, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, integral_const_mul]

omit [CompactSpace K] [IsFiniteMeasure ν] [Module.Finite ℚ A] in
/-- A left translate of a convolution is obtained by translating the weight on the left. -/
theorem compactLeftConvolution_translate [IsTopologicalGroup K] [ν.IsMulLeftInvariant]
    (a : C(K, ℂ)) (f : G₁ → ℂ) (z : K) (g : G₁) :
    compactLeftConvolution σ ν ι a f ((ι z)⁻¹ * g) =
      compactLeftConvolution σ ν ι (leftRegular z a) f g := by
  let F (k : K) : ℂ := a (z⁻¹ * k) * f ((ι k)⁻¹ * g)
  change _ = ∫ k, F k ∂ν
  rw [← integral_mul_left_eq_self F z]
  simp only [compactLeftConvolution, F, inv_mul_cancel_left, map_mul, mul_inv_rev, mul_assoc]

variable [T2Space K] [SecondCountableTopology K]

/-- Integrating the convolution against a continuous representation gives the composition
of the compact averaging operator with the integrated section function. -/
theorem integral_compactLeftConvolution_smul_action
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (R : G₁ →* (V →L[ℂ] V)) (hR : IsContinuousRepresentation R)
    (hι : Continuous ι) (a : C(K, ℂ)) {f : G₁ → ℂ} (hf : Continuous f)
    (hs : HasCompactSupport f) (μ : Measure G₁) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (v : V) :
    ∫ g, compactLeftConvolution σ ν ι a f g • R g v ∂μ =
      compactAverage ν (A := R.comp ι) (hR.comp ((hι.comp continuous_fst).prodMk continuous_snd)) a
        (∫ g, f g • R g v ∂μ) := by
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let F (g : G₁) : V := f g • R g v
  have hF : Integrable F μ :=
    (hf.smul (hR.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      hs.smul_right
  let H (p : G₁ × K) : V := (a p.2 * f ((ι p.2)⁻¹ * p.1)) • R p.1 v
  have hH : Integrable H (μ.prod ν) := by
    have hc : Continuous H :=
      ((a.continuous.comp continuous_snd).mul
        (hf.comp ((hι.comp continuous_snd).inv.mul continuous_fst))).smul
          (hR.comp (continuous_fst.prodMk continuous_const))
    refine hc.integrable_of_hasCompactSupport ?_
    let M := (fun p : G₁ × K => (ι p.2 * p.1, p.2)) '' (tsupport f ×ˢ univ)
    have hM : IsCompact M := (hs.prod isCompact_univ).image
      (((hι.comp continuous_snd).mul continuous_fst).prodMk continuous_snd)
    refine HasCompactSupport.intro hM fun p hp => ?_
    have hz : f ((ι p.2)⁻¹ * p.1) = 0 := by
      by_contra hn
      exact hp ⟨((ι p.2)⁻¹ * p.1, p.2), ⟨subset_tsupport _ hn, mem_univ _⟩, by simp⟩
    simp [H, hz]
  calc
    _ = ∫ g : G₁, ∫ k : K, H (g, k) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      rw [compactLeftConvolution, ← integral_smul_const]
    _ = ∫ k : K, ∫ g : G₁, H (g, k) ∂μ ∂ν := integral_integral_swap hH
    _ = _ := by
      rw [compactAverage_apply]
      apply integral_congr_ae
      filter_upwards with k
      change (∫ g : G₁, H (g, k) ∂μ) = a k • R (ι k) (∫ g, F g ∂μ)
      calc
        _ = ∫ g : G₁, a k • R (ι k) (F ((ι k)⁻¹ * g)) ∂μ := by
          apply integral_congr_ae
          filter_upwards with g
          simp only [H, F, map_smul, smul_smul, ← mul_apply_eq_comp, ← map_mul,
            mul_inv_cancel_left]
        _ = ∫ g : G₁, a k • R (ι k) (F g) ∂μ :=
          integral_mul_left_eq_self (fun g => a k • R (ι k) (F g)) _
        _ = _ := by rw [integral_smul, (R (ι k)).integral_comp_comm hF]

end Convolution

end Langlands.Shimura.KottwitzReal
