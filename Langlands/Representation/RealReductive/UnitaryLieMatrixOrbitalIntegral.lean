import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm
import Langlands.Representation.RealReductive.UnitaryHaarGrowth
import Langlands.Representation.RealReductive.UnitaryLieConjugatorBound

/-!
# Smooth ambient orbital integrals near regular diagonal matrices

The interpolation polynomials of a fixed regular diagonal matrix remain
close to its coordinate projections on an ambient neighborhood. A
signature-unitary conjugator with bounded image of a matrix in this
neighborhood stays in a compact ball. This permits differentiation of the
orbital integral in ambient matrix directions.
-/

open Filter Function Langlands.Analysis Langlands.Shimura Matrix MeasureTheory
  MeasureTheory.Measure Set Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

open private unitaryMatrices_inv matrixUnitAt norm_spectralProjection_conj_apply
  spectralProjection_conj from Langlands.Representation.RealReductive.UnitaryRegularOrbital
open private norm_entry_le_linfty_opNorm linfty_opNorm_le_of_entry_norm_le from
  Langlands.Representation.RealReductive.UnitaryLieConjugatorBound
open private spectralDenominator continuous_indexProduct from
  Langlands.Shimura.PEL.HarrisShelstadRegularCompactness

/-- Conjugation of the ambient matrix algebra by the inverse of `g`. -/
def unitaryLieMatrixConjugation (g : G) : A →L[ℝ] A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => unitaryMatrices ι n p g⁻¹ * X * unitaryMatrices ι n p g
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun r X => by simp }

theorem continuous_unitaryLieMatrixConjugation :
    Continuous (unitaryLieMatrixConjugation (ι := ι) (n := n) (p := p)) := by
  apply continuous_clm_apply.mpr
  intro X
  exact ((isClosedEmbedding_unitaryMatrices.continuous.comp continuous_inv).mul
    continuous_const).mul isClosedEmbedding_unitaryMatrices.continuous

private theorem continuous_diagonalSpectralProjection_fixed (d : Fin n → ℂ) (k : Fin n) :
    Continuous (diagonalSpectralProjection d k) := by
  change Continuous (fun X : Mat => (spectralDenominator d k)⁻¹ • indexProduct X (Finset.univ.erase k) d)
  have hc : Continuous (fun X : Mat => (d, X)) := continuous_const.prodMk continuous_id
  exact (continuous_const : Continuous fun _ : Mat => (spectralDenominator d k)⁻¹).smul
    ((continuous_indexProduct (Finset.univ.erase k)).comp hc)

private theorem diagonalSpectralProjection_conj_matrix (u : Matˣ) (d : Fin n → ℂ)
    (k : Fin n) (X : Mat) :
    diagonalSpectralProjection d k ((↑(u⁻¹) : Mat) * X * (↑u : Mat)) =
      (↑(u⁻¹) : Mat) * diagonalSpectralProjection d k X * (↑u : Mat) := by
  change (spectralDenominator d k)⁻¹ • indexProduct
      ((↑(u⁻¹) : Mat) * X * (↑u : Mat)) (Finset.univ.erase k) d =
    (↑(u⁻¹) : Mat) * ((spectralDenominator d k)⁻¹ • indexProduct X (Finset.univ.erase k) d) * (↑u : Mat)
  have he := indexProduct_conj u⁻¹ X (Finset.univ.erase k) d
  rw [inv_inv] at he
  rw [he, Matrix.mul_smul, Matrix.smul_mul]

set_option maxHeartbeats 1000000 in
/-- For a fixed tuple of regular diagonal matrices, nearby matrices have
their conjugators into a bounded set in one compact matrix ball. -/
theorem exists_compact_unitaryLieMatrixConjugators (d : ι → Fin n → ℂ)
    (hd : ∀ i, Injective (d i)) (s : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ∀ᶠ X in 𝓝 (fun i => diagonal (d i) : A),
      ∀ g : G, ‖unitaryLieMatrixConjugation g X‖ ≤ s → g ∈ K := by
  let U : A →L[ℝ] A := (productUnitaryInvolution ι n p).linear.toContinuousLinearMap
  obtain ⟨C₀, hC₀, hU⟩ := U.bound
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hInv (g : G) : ‖unitaryMatrices ι n p g⁻¹‖ ≤ C * ‖unitaryMatrices ι n p g‖ := by
    rw [unitaryMatrices_inv]
    exact (hU _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let b : ℝ := max 1 (n : ℝ)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  let ε : ℝ := (2 * b ^ 2 * C)⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let E (k : Fin n) : Mat := diagonal (Pi.single k 1)
  let P (i : ι) (k : Fin n) := diagonalSpectralProjection (d i) k
  let D : A := fun i => diagonal (d i)
  have hP (i : ι) (k : Fin n) : Continuous (P i k) :=
    continuous_diagonalSpectralProjection_fixed _ _
  have hPd (i : ι) (k : Fin n) : P i k (D i) = E k := by
    simpa [P, D, E] using spectralProjection_conj (1 : Matˣ) (d i) (hd i) k
  have hNear : ∀ᶠ X in 𝓝 D, ∀ i k, ‖E k - P i k (X i)‖ ≤ ε := by
    simp only [eventually_all]
    intro i k
    have hc : Continuous (fun X : A => ‖E k - P i k (X i)‖) :=
      (continuous_const.sub ((hP i k).comp (continuous_apply i))).norm
    have hsmall : ‖E k - P i k (D i)‖ < ε := by rwa [hPd, sub_self, norm_zero]
    exact (hc.continuousAt.eventually_lt_const hsmall).mono (fun _ hx => hx.le)
  have hPoly (ik : ι × Fin n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : Mat,
      ‖Y‖ ≤ s → ‖P ik.1 ik.2 Y‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Mat) s).exists_bound_of_continuousOn
      (hP ik.1 ik.2).continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun Y hY => ?_⟩
    exact (hB Y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hY)).trans
      (le_max_right _ _)
  choose Bs hBs using hPoly
  let B := ∑ ik : ι × Fin n, Bs ik
  have hB : 0 ≤ B := Finset.sum_nonneg fun ik _ => (hBs ik).1
  let R := Real.sqrt (2 * b ^ 2 * B)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let K := (unitaryMatrices ι n p) ⁻¹' Metric.closedBall 0 R
  refine ⟨K, isClosedEmbedding_unitaryMatrices.isCompact_preimage (isCompact_closedBall _ _), ?_⟩
  filter_upwards [hNear] with X hX
  intro g hY
  let u := unitaryMatrices ι n p g
  let v := unitaryMatrices ι n p g⁻¹
  let Y := unitaryLieMatrixConjugation g X
  let T := B + C * ε * ‖u‖ ^ 2
  have hT : 0 ≤ T := add_nonneg hB (by positivity)
  have hproj (i : ι) (k : Fin n) : ‖v i * E k * u i‖ ≤ T := by
    have hpoly : P i k (Y i) = v i * P i k (X i) * u i :=
      diagonalSpectralProjection_conj_matrix (matrixUnitAt g i) (d i) k (X i)
    have hYi := (norm_le_pi_norm Y i).trans hY
    have h1 : ‖v i * P i k (X i) * u i‖ ≤ B := by
      rw [← hpoly]
      exact ((hBs (i, k)).2 _ hYi).trans
        (Finset.single_le_sum (fun j _ => (hBs j).1) (Finset.mem_univ (i, k)))
    have hv : ‖v i‖ ≤ C * ‖u‖ := (norm_le_pi_norm v i).trans (hInv g)
    have h2 : ‖v i * (E k - P i k (X i)) * u i‖ ≤ C * ε * ‖u‖ ^ 2 := by
      calc
        _ ≤ (‖v i‖ * ‖E k - P i k (X i)‖) * ‖u i‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (C * ‖u‖ * ε) * ‖u‖ :=
          mul_le_mul (mul_le_mul hv (hX i k) (norm_nonneg _) (by positivity))
            (norm_le_pi_norm u i) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have he : v i * E k * u i =
        v i * P i k (X i) * u i + v i * (E k - P i k (X i)) * u i := by noncomm_ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have he (i : ι) (k a : Fin n) : ‖u i k a‖ ≤ Real.sqrt T := by
    have h := norm_spectralProjection_conj_apply g i (d i) (hd i) k a
    change ‖P i k (v i * D i * u i) a a‖ = ‖u i k a‖ ^ 2 at h
    have hE : P i k (v i * D i * u i) = v i * E k * u i :=
      spectralProjection_conj (matrixUnitAt g i) (d i) (hd i) k
    rw [hE] at h
    have h' : ‖u i k a‖ ^ 2 ≤ T := h.symm.trans_le
      ((norm_entry_le_linfty_opNorm (v i * E k * u i) a a).trans (hproj i k))
    exact (Real.le_sqrt (norm_nonneg _) hT).2 h'
  have hu : ‖u‖ ≤ b * Real.sqrt T := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (linfty_opNorm_le_of_entry_norm_le _ (Real.sqrt_nonneg _) (he i)).trans
      (by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hu2 : ‖u‖ ^ 2 ≤ b ^ 2 * T := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hT])
  have hε' : b ^ 2 * (C * ε) = 1 / 2 := by
    dsimp only [ε]
    field_simp
  have hR' : ‖u‖ ^ 2 ≤ 2 * b ^ 2 * B := by
    rw [show b ^ 2 * T = b ^ 2 * B + (b ^ 2 * (C * ε)) * ‖u‖ ^ 2 by dsimp [T]; ring,
      hε'] at hu2
    linarith
  change u ∈ Metric.closedBall 0 R
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 hR'

/-- Haar integration of an ambient test over the conjugates of a matrix. -/
def unitaryLieMatrixOrbitGroupIntegral (μ : Measure G) (F : A → ℂ) (X : A) : ℂ :=
  ∫ g : G, F (unitaryLieMatrixConjugation g X) ∂μ

theorem unitaryLieMatrixOrbitGroupIntegral_torusAngleMap (μ : Measure G) (F : A → ℂ)
    (θ : TorusAngles ι n) :
    unitaryLieMatrixOrbitGroupIntegral μ F (torusAngleMap ι n θ) =
      unitaryLieTorusOrbitGroupIntegral μ F θ := rfl

theorem unitaryLieMatrixOrbitGroupIntegral_conj (μ : Measure G) [IsHaarMeasure μ]
    (F : A → ℂ) (h : G) (X : A) :
    unitaryLieMatrixOrbitGroupIntegral μ F (unitaryLieMatrixConjugation h X) =
      unitaryLieMatrixOrbitGroupIntegral μ F X := by
  have hh (g : G) : unitaryLieMatrixConjugation g (unitaryLieMatrixConjugation h X) =
      unitaryLieMatrixConjugation (h * g) X := by
    change unitaryMatricesHom g⁻¹ *
      (unitaryMatricesHom h⁻¹ * X * unitaryMatricesHom h) * unitaryMatricesHom g =
      unitaryMatricesHom (h * g)⁻¹ * X * unitaryMatricesHom (h * g)
    simp only [_root_.mul_inv_rev, map_mul]
    noncomm_ring
  simp only [unitaryLieMatrixOrbitGroupIntegral, hh]
  exact integral_mul_left_eq_self (fun g : G => F (unitaryLieMatrixConjugation g X)) h

private theorem smoothCompactFamily_unitaryLieMatrixConjugation {K : Set G}
    (hK : IsCompact K) {F : A → ℂ} (hF : ContDiff ℝ ∞ F) :
    SmoothCompactFamily (fun (g : K) => F ∘ unitaryLieMatrixConjugation g.val) := by
  refine ⟨fun g => hF.comp (unitaryLieMatrixConjugation g.val).contDiff, ?_,
    ⟨univ, (isCompact_iff_compactSpace.mp hK).isCompact_univ, by simp⟩⟩
  intro j
  let L : K × A → A →L[ℝ] A := fun q => unitaryLieMatrixConjugation q.1.val
  have hL : Continuous L :=
    continuous_unitaryLieMatrixConjugation.comp (continuous_subtype_val.comp continuous_fst)
  have hX : Continuous (fun q : K × A => L q q.2) := hL.clm_apply continuous_snd
  let comp := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => A) (fun _ : Fin j => A) ℂ
  have hc : Continuous (fun q : K × A => comp (fun _ => L q)) :=
    comp.cont.comp (continuous_pi fun _ => hL)
  have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (hc.clm_apply ((hF.continuous_iteratedFDeriv hj).comp hX)).congr fun q => ?_
  exact ((L q).iteratedFDeriv_comp_right hF q.2 hj).symm

set_option maxHeartbeats 600000 in
/-- The orbital integral is smooth at any regular diagonal matrix and
its full ambient derivatives are obtained by differentiating the test
pullbacks under the integral. -/
theorem contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (d : ι → Fin n → ℂ)
    (hd : ∀ i, Injective (d i)) :
    let D : A := fun i => diagonal (d i)
    ContDiffAt ℝ ∞ (unitaryLieMatrixOrbitGroupIntegral μ F) D ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (unitaryLieMatrixOrbitGroupIntegral μ F) D =
        ∫ g : G, iteratedFDeriv ℝ j (F ∘ unitaryLieMatrixConjugation g) D ∂μ := by
  let D : A := fun i => diagonal (d i)
  obtain ⟨s, hs⟩ := hS.isBounded.exists_norm_le
  obtain ⟨K, hK, hnear⟩ := exists_compact_unitaryLieMatrixConjugators (p := p) d hd s
  have hzero : ∀ᶠ X in 𝓝 D, ∀ g ∉ K, F (unitaryLieMatrixConjugation g X) = 0 := by
    filter_upwards [hnear] with X hX g hg
    by_contra hn
    exact hg (hX g (hs _ (subset_tsupport _ hn)))
  have hmeas : MeasurableSet K := hK.isClosed.measurableSet
  let ν : Measure K := μ.comap Subtype.val
  have hν : ν univ = μ K := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ => MeasurableSet.subtype_image hmeas) _ MeasurableSet.univ]
    simp
  have : IsFiniteMeasure ν := ⟨hν.symm ▸ hK.measure_lt_top⟩
  have : SecondCountableTopology A := by
    change SecondCountableTopology (ι → Fin n → Fin n → ℂ)
    infer_instance
  have : SecondCountableTopology G :=
    isClosedEmbedding_unitaryMatrices.isEmbedding.secondCountableTopology
  let J (X : A) : ℂ := ∫ g : K, F (unitaryLieMatrixConjugation g.val X) ∂ν
  have hloc : unitaryLieMatrixOrbitGroupIntegral μ F =ᶠ[𝓝 D] J := by
    filter_upwards [hzero] with X hX
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hX).symm.trans
      (integral_subtype_comap hmeas (fun g : G => F (unitaryLieMatrixConjugation g X))).symm
  have hFam := smoothCompactFamily_unitaryLieMatrixConjugation (p := p) hK hF
  refine ⟨(contDiff_integral_family (μ := ν) hFam).contDiffAt.congr_of_eventuallyEq hloc, ?_⟩
  intro j
  have h0 (g : G) (hg : g ∉ K) :
      iteratedFDeriv ℝ j (F ∘ unitaryLieMatrixConjugation g) D = 0 := by
    have h : F ∘ unitaryLieMatrixConjugation g =ᶠ[𝓝 D] 0 :=
      hzero.mono fun X hX => hX g hg
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  calc
    _ = iteratedFDeriv ℝ j J D := (hloc.iteratedFDeriv ℝ j).eq_of_nhds
    _ = ∫ g : K, iteratedFDeriv ℝ j (F ∘ unitaryLieMatrixConjugation g.val) D ∂ν :=
      congrFun (iteratedFDeriv_integral_family (μ := ν) hFam j) D
    _ = ∫ g : G, iteratedFDeriv ℝ j (F ∘ unitaryLieMatrixConjugation g) D ∂μ :=
      (integral_subtype_comap hmeas _).trans (setIntegral_eq_integral_of_forall_compl_eq_zero h0)

end

end Langlands.RealReductive
