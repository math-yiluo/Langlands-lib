import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Archimedean.ComplexDuality.GramWeight
import Langlands.Analysis.Meromorphic.SliceMeasurability
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationSeminormBoundStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetOpenCellBridge
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetProfileApproximation
import Langlands.Global.RankinSelberg.ComplexJacquetChamberConvergence
import Langlands.Global.RankinSelberg.ComplexGodementCompactPairing
import Langlands.Analysis.ProbabilityInvariantInversion
import Langlands.Analysis.SeveralComplex.Hartogs.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Entire continuation of the Jacquet integral from a uniform seminorm bound

The seminorm bound `KPComplexJacquetContinuationSeminormBoundStatement` for the `U(r)`-finite flat
families implies the entire continuation `KPComplexJacquetEntireContinuationStatement` for all flat
families: approximate the profile of a flat family by compact-finite profiles, continue the
Jacquet integrals of the approximating families, and pass to the locally uniform limit.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator Manifold ContDiff Matrix

set_option autoImplicit false

-- The operator norm and the product topology on matrices agree definitionally, but resolving
-- the charts on `GL_n(ℂ)` needs reduction through the normed-ring instances.
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open private differentiableOn_of_locallyUniformLimit from Langlands.Analysis.Meromorphic.SliceMeasurability

open Langlands.Archimedean
open Langlands.Archimedean.UnitaryFinitePolynomial (leftConvolution leftConvolution_apply
  unitaryNormalizedPeaks)
open Langlands.Archimedean.ComplexGramFormula (phaseUnit norm_phaseUnit)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseMatrix phaseMatrix_val)
open Langlands.Archimedean.ComplexPartialJacquet (IsPhasePower IsStrictlyDominant)
open Langlands.Analysis.SeveralComplex (differentiableOn_prod_of_separately)
open Langlands.Global.RankinSelbergGlobal
open Langlands.Global.RankinSelbergGlobal.ComplexCompactProfileFamily (IsCompactProfile
  standardSection standardSection_mem standardSection_unitary phase_borel_character)
open Langlands.Global.RankinSelbergGlobal.ComplexGodementJacquetComparison (openCellIntegral)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence (radialChar
  sphericalMajorant sphericalMajorant_mem norm_mul_le_sphericalMajorant
  complexJacquetOpenCellConvergence)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetContinuation
  (complexJacquetUniformContinuation)
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative
  contMDiff_iteratedRightDerivative)
open Langlands.GeneralLinear (weylLong)

local instance kpReductionUnipotentMeasurable (m : ℕ) :
    MeasurableSpace (GeneralLinear.upperUnipotent m ℂ) := borel _
local instance kpReductionUnipotentBorel (m : ℕ) :
    BorelSpace (GeneralLinear.upperUnipotent m ℂ) := ⟨rfl⟩

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "G" n:max => Langlands.GeneralLinear n ℂ

local instance kpReductionUnitaryMeasurable (n : ℕ) : MeasurableSpace (U n) := borel _
local instance kpReductionUnitaryBorel (n : ℕ) : BorelSpace (U n) := ⟨rfl⟩

/-! ## Holomorphy of locally uniform limits on `ℂ^n` -/

/-- A locally uniform limit of holomorphic functions on an open subset of `ℂ^n` is holomorphic:
by induction on `n`, holomorphy in the first variable (the one-variable theorem) and in the
remaining ones (induction) give joint holomorphy by Hartogs' theorem. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn_pi (n : ℕ) :
    ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {V : Set (Fin n → ℂ)}
      {F : ι → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ},
      IsOpen V → TendstoLocallyUniformlyOn F f l V →
      (∀ᶠ j in l, DifferentiableOn ℂ (F j) V) → DifferentiableOn ℂ f V :=
  differentiableOn_of_locallyUniformLimit n

/-! ## The Jacquet integral at dominant parameters -/

/-- The positive radial characters `z ↦ |z|_ℂ^{tₗ}` are phase powers with exponents `tₗ`. -/
theorem radialChar_isPhasePower (t : ℕ → ℝ) : IsPhasePower (radialChar t) (fun l => (t l : ℂ)) where
  eq l z := by simp [radialChar, norm_phaseUnit]
  one l := by simp [radialChar]
  norm_phase l z := by simp [radialChar, norm_phaseUnit]

variable {r : ℕ}

/-- At dominant parameters the Jacquet integral is additive on the principal series. -/
theorem kpComplexCoordinateJacquetIntegral_sub {k : Fin (r + 1) → ℤ} {s : Fin (r + 1) → ℂ}
    (hs : s ∈ kpComplexDominantRegion (r + 1)) {f f' : G (r + 1) → ℂ}
    (hf : f ∈ principalSeries ℂ (r + 1) (kpComplexCharacterFamily k s))
    (hf' : f' ∈ principalSeries ℂ (r + 1) (kpComplexCharacterFamily k s)) :
    kpComplexCoordinateJacquetIntegral (f - f') =
      kpComplexCoordinateJacquetIntegral f - kpComplexCoordinateJacquetIntegral f' := by
  have hχ := kpComplexCharacterFamily_isPhasePower k s
  have he := isStrictlyDominant_kpExponent hs
  simp only [kpComplexCoordinateJacquetIntegral_eq_openCellIntegral]
  unfold openCellIntegral
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_openCellIntegrand_of_borelCovariance hχ he hf.1.continuous hf.2)
    (integrable_openCellIntegrand_of_borelCovariance hχ he hf'.1.continuous hf'.2)

/-- The integral over the open cell of the spherical majorant of the exponents `Re sᵢ`. -/
def jacquetMajorantIntegral (s : Fin (r + 1) → ℂ) : ℝ :=
  ∫ u, ‖sphericalMajorant (r + 1) (fun l => (kpExponent s l).re)
      (weylLong (r + 1) ℂ * u.val * 1)‖ ∂entryHaar complexStandardMeasure (r + 1)

/-- At dominant parameters the Jacquet integral of a vector of the principal series is bounded by
its supremum on `U(r)` times the integral of the spherical majorant. -/
theorem norm_kpComplexCoordinateJacquetIntegral_le {k : Fin (r + 1) → ℤ} {s : Fin (r + 1) → ℂ}
    (hs : s ∈ kpComplexDominantRegion (r + 1)) {f : G (r + 1) → ℂ}
    (hf : f ∈ principalSeries ℂ (r + 1) (kpComplexCharacterFamily k s)) {C : ℝ}
    (hC : ∀ κ ∈ unitaryCompact ℂ (r + 1), ‖f κ‖ ≤ C) :
    ‖kpComplexCoordinateJacquetIntegral f‖ ≤ C * jacquetMajorantIntegral s := by
  have hχ := kpComplexCharacterFamily_isPhasePower k s
  have he := isStrictlyDominant_kpExponent hs
  have hdom : IsStrictlyDominant (fun l => (((kpExponent s l).re : ℝ) : ℂ)) r := by
    simpa only [IsStrictlyDominant, Complex.ofReal_re] using he
  have hP := complexJacquetOpenCellConvergence r complexStandardMeasure _ _
    (radialChar_isPhasePower fun l => (kpExponent s l).re) hdom _
    (sphericalMajorant_mem (r + 1) fun l => (kpExponent s l).re).1 1
  have hC' : ∀ κ ∈ unitaryCompact ℂ (r + 1), ‖f (κ * 1)‖ ≤ C := fun κ hκ => by
    simpa only [mul_one] using hC κ hκ
  rw [kpComplexCoordinateJacquetIntegral_eq_openCellIntegral, jacquetMajorantIntegral,
    ← integral_const_mul]
  unfold openCellIntegral
  refine norm_integral_le_of_norm_le (hP.norm.const_mul C) (ae_of_all _ fun u => ?_)
  rw [norm_mul, show ‖complexWhittakerCharacter (-1 : ℂˣ) u.val‖ = 1 by
    simp [complexWhittakerCharacter], mul_one]
  have h := norm_mul_le_sphericalMajorant hχ hf.2 1 hC' (weylLong (r + 1) ℂ * u.val)
  simpa only [mul_one] using h

/-! ## Profiles of flat families -/

/-- The restriction of a vector of the principal series of `(k, p)` to `U(n)` has the torus
covariance of the weights `k`. -/
theorem principalSeries_phaseMatrix_mul {n : ℕ} {k : Fin n → ℤ} {p : Fin n → ℂ} {f : G n → ℂ}
    (hf : f ∈ principalSeries ℂ n (kpComplexCharacterFamily k p)) (a : Fin n → ℂˣ) (κ : U n) :
    f (Unitary.toUnits (phaseMatrix a * κ)) =
      (∏ i : Fin n, ((phaseUnit (a i) : ℂˣ) : ℂ) ^ k i) * f (Unitary.toUnits κ) := by
  rw [principalSeries_kpComplexCharacterFamily] at hf
  have hphase : Unitary.toUnits (phaseMatrix a) =
      GeneralLinear.Iwasawa.diagonalUnits (fun i => phaseUnit (a i)) := by
    apply Units.ext
    change (phaseMatrix a).val = _
    rw [phaseMatrix_val]
    rfl
  rw [map_mul, hphase]
  have h := hf.2 (fun i => phaseUnit (a i)) 1 (Unitary.toUnits κ)
  simpa only [Subgroup.coe_one, mul_one, phase_borel_character] using h

/-- The difference of two left convolutions, as one integral. -/
theorem integral_sub_mul_eq_leftConvolution_sub {n : ℕ} [MeasurableSpace (U n)]
    [BorelSpace (U n)] (μ : Measure (U n)) [IsFiniteMeasure μ] (w₁ w₂ u : C(U n, ℂ)) (x : U n) :
    ∫ k, (w₁ - w₂) k * u (k⁻¹ * x) ∂μ = leftConvolution μ w₁ u x - leftConvolution μ w₂ u x := by
  have hc (v : C(U n, ℂ)) : Integrable (fun k => v k * u (k⁻¹ * x)) μ :=
    (v.continuous.mul (u.continuous.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [leftConvolution_apply, leftConvolution_apply, ← integral_sub (hc w₁) (hc w₂)]
  congr 1
  funext k
  rw [ContinuousMap.sub_apply, sub_mul]

/-! ## The reduction -/

/-- A smooth flat family is approximated by compact-finite right averages. The same
kernels recover evaluation at the identity on every continuous function, and the
entire continuations of the Jacquet integrals converge at every parameter. -/
def KPComplexJacquetApproximation {n : ℕ} (k : Fin n → ℤ)
    (F : (Fin n → ℂ) → G n → ℂ) : Prop :=
  let μ := ComplexGodement.compactMatrixHaar n
  ∃ (w : ℕ → C(U n, ℂ)) (H : ℕ → (Fin n → ℂ) → G n → ℂ)
      (c : ℕ → (Fin n → ℂ) → ℂ) (c₀ : (Fin n → ℂ) → ℂ),
    (∀ u : C(U n, ℂ), Tendsto (fun t => ∫ y, w t y * u y ∂μ) atTop (𝓝 (u 1))) ∧
    (∀ t, IsKPComplexFlatFamily k (H t)) ∧
    (∀ t s, H t s ∈ kFiniteFunctions (principalSeries ℂ n (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ n)) ∧
    (∀ t s x, H t s x = ∫ y, w t y * F s (x * Unitary.toUnits y) ∂μ) ∧
    (∀ t, Differentiable ℂ (c t)) ∧
    (∀ t, ∀ s ∈ kpComplexDominantRegion n, c t s = kpComplexCoordinateJacquetIntegral (H t s)) ∧
    (∀ s, Tendsto (fun t => c t s) atTop (𝓝 (c₀ s))) ∧ Differentiable ℂ c₀ ∧
    ∀ s ∈ kpComplexDominantRegion n, c₀ s = kpComplexCoordinateJacquetIntegral (F s)

/-- The normalized peaks give the approximation in positive rank. -/
theorem kpComplexJacquetApproximation_succ
    (hSB : KPComplexJacquetContinuationSeminormBoundStatement) (k : Fin (r + 1) → ℤ)
    (F : (Fin (r + 1) → ℂ) → G (r + 1) → ℂ) (hF : IsKPComplexFlatFamily k F) :
    KPComplexJacquetApproximation k F := by
  classical
  -- normalized Haar measure on `U(r+1)` and the normalized polynomial peaks
  let μ := ComplexGodement.compactMatrixHaar (r + 1)
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (U (r + 1)) μ
  obtain ⟨Cp, hCp, hPeaks⟩ := unitaryNormalizedPeaks (r + 1) μ r.succ_pos
  choose w hw hPos hMass hMom hRight using fun t : ℕ => hPeaks (t + 1) t.succ_pos
  have hMom' (t : ℕ) : (∫ x, ‖(x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) - 1‖ * (w t x).re ∂μ) ≤
      Cp / ((t : ℝ) + 1) := by
    have h := hMom t
    push_cast at h
    exact h
  -- the profile of the family and its compact-finite approximations
  have hF0 := hF.1 0
  let Φ : C(U (r + 1), ℂ) :=
    ⟨fun κ => F 0 (Unitary.toUnits κ), hF0.1.continuous.comp continuous_unitary_toUnits⟩
  have hΦ (a : Fin (r + 1) → ℂˣ) (κ : U (r + 1)) :
      Φ (phaseMatrix a * κ) = (∏ i, ((phaseUnit (a i) : ℂˣ) : ℂ) ^ k i) * Φ κ :=
    principalSeries_phaseMatrix_mul hF0 a κ
  let ψ (t : ℕ) : C(U (r + 1), ℂ) := leftConvolution μ (w t) Φ
  have hψ (t : ℕ) : IsCompactProfile k (ψ t) :=
    isCompactProfile_leftConvolution μ (hw t) (hRight t) hΦ
  let Gt (t : ℕ) (s : Fin (r + 1) → ℂ) : G (r + 1) → ℂ := standardSection s (ψ t)
  have hGmem (t : ℕ) (s : Fin (r + 1) → ℂ) : Gt t s ∈ kFiniteFunctions
      (principalSeries ℂ (r + 1) (kpComplexCharacterFamily k s)) (unitaryCompact ℂ (r + 1)) := by
    rw [kFiniteFunctions_kpComplexCharacterFamily]
    exact standardSection_mem (hψ t) s
  have hGunit (t : ℕ) (s : Fin (r + 1) → ℂ) (κ : U (r + 1)) :
      Gt t s (Unitary.toUnits κ) = ψ t κ :=
    standardSection_unitary s _ κ
  have hunit (κ : G (r + 1)) (hκ : κ ∈ unitaryCompact ℂ (r + 1)) :
      ∃ κ' : U (r + 1), Unitary.toUnits κ' = κ :=
    ⟨⟨κ.val, hκ⟩, Units.ext rfl⟩
  -- the entire continuations of the approximating families
  choose W hWc hWd hWb hWeq using fun t : ℕ =>
    complexJacquetUniformContinuation r complexStandardMeasure (-1) k (ψ t) (hψ t)
  let c (t : ℕ) (s : Fin (r + 1) → ℂ) : ℂ := W t s 1
  have hcd (t : ℕ) : Differentiable ℂ (c t) := hWd t 1
  have hcJ (t : ℕ) (s : Fin (r + 1) → ℂ) (hs : s ∈ kpComplexDominantRegion (r + 1)) :
      c t s = kpComplexCoordinateJacquetIntegral (Gt t s) := by
    rw [kpComplexCoordinateJacquetIntegral_eq_openCellIntegral]
    exact hWeq t s ((mem_kpComplexDominantRegion_iff_chamber s).mp hs) 1
  -- the continuations are uniformly Cauchy on compact sets
  have hCauchy (K : Set (Fin (r + 1) → ℂ)) (hK : IsCompact K) : UniformCauchySeqOn c atTop K := by
    obtain ⟨S, M, hSkew, hBound⟩ := hSB (r + 1) k K hK
    let u (D : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) : C(U (r + 1), ℂ) :=
      ⟨fun κ => iteratedRightDerivative ℂ D (F 0) (Unitary.toUnits κ),
        (contMDiff_iteratedRightDerivative hF0.1 D).continuous.comp continuous_unitary_toUnits⟩
    let e (t : ℕ) : ℝ := ∑ D ∈ S, ‖leftConvolution μ (w t) (u D) - u D‖
    have he0 : Tendsto e atTop (𝓝 0) := by
      have h := tendsto_finsetSum S fun D (_ : D ∈ S) =>
        tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_leftConvolution μ hCp hPos hMass hMom' hRight (u D))
      rw [Finset.sum_const_zero] at h
      exact h
    have he_nonneg (t : ℕ) : 0 ≤ e t := Finset.sum_nonneg fun D _ => norm_nonneg _
    have hterm (t : ℕ) (D : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) (hD : D ∈ S) :
        ‖leftConvolution μ (w t) (u D) - u D‖ ≤ e t :=
      Finset.single_le_sum (f := fun D => ‖leftConvolution μ (w t) (u D) - u D‖)
        (fun D _ => norm_nonneg _) hD
    have hpair (t t' : ℕ) : ∀ s ∈ K, ‖c t s - c t' s‖ ≤ M * (e t + e t') := by
      refine hBound (fun s => Gt t s - Gt t' s)
        ⟨fun s => sub_mem (hGmem t s).1 (hGmem t' s).1, ?_⟩
        (fun s => sub_mem (hGmem t s) (hGmem t' s)) (fun s => c t s - c t' s)
        ((hcd t).sub (hcd t')) (fun s hs => ?_) (e t + e t') ?_
      · intro s s' κ hκ
        obtain ⟨κ', rfl⟩ := hunit κ hκ
        simp only [Pi.sub_apply, hGunit]
      · rw [hcJ t s hs, hcJ t' s hs,
          kpComplexCoordinateJacquetIntegral_sub hs (hGmem t s).1 (hGmem t' s).1]
      · intro D hD κ hκ
        obtain ⟨κ', rfl⟩ := hunit κ hκ
        have hfH (x : U (r + 1)) : (Gt t 0 - Gt t' 0) (Unitary.toUnits x) =
            ∫ y, (w t - w t') y * F 0 (Unitary.toUnits (y⁻¹ * x)) ∂μ := by
          rw [Pi.sub_apply, hGunit, hGunit]
          exact (integral_sub_mul_eq_leftConvolution_sub μ (w t) (w t') Φ x).symm
        have hR := iteratedRightDerivative_eq_integral μ hF0.1
          (sub_mem (hGmem t 0).1 (hGmem t' 0).1).1 hfH D (hSkew D hD) κ'
        have hL := integral_sub_mul_eq_leftConvolution_sub μ (w t) (w t') (u D) κ'
        have hE : iteratedRightDerivative ℂ D ((fun s => Gt t s - Gt t' s) 0)
            (Unitary.toUnits κ') =
            leftConvolution μ (w t) (u D) κ' - leftConvolution μ (w t') (u D) κ' :=
          hR.trans hL
        rw [hE]
        calc ‖leftConvolution μ (w t) (u D) κ' - leftConvolution μ (w t') (u D) κ'‖
            = ‖(leftConvolution μ (w t) (u D) - u D) κ' -
                (leftConvolution μ (w t') (u D) - u D) κ'‖ := by
              simp only [ContinuousMap.sub_apply, sub_sub_sub_cancel_right]
          _ ≤ ‖(leftConvolution μ (w t) (u D) - u D) κ'‖ +
                ‖(leftConvolution μ (w t') (u D) - u D) κ'‖ := norm_sub_le _ _
          _ ≤ e t + e t' :=
              add_le_add ((ContinuousMap.norm_coe_le_norm _ _).trans (hterm t D hD))
                ((ContinuousMap.norm_coe_le_norm _ _).trans (hterm t' D hD))
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (2 * |M|)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 he0).2 δ hδ)
    refine ⟨N, fun m hm n hn s hs => ?_⟩
    rw [dist_eq_norm]
    have h1 := hpair m n s hs
    have h2 : M * (e m + e n) ≤ |M| * (e m + e n) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (add_nonneg (he_nonneg m) (he_nonneg n))
    have h3 : |M| * (e m + e n) ≤ |M| * (2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hN m hm, hN n hn]) (abs_nonneg M)
    linarith
  -- the limit and its holomorphy
  have hlimit (s : Fin (r + 1) → ℂ) : ∃ z, Tendsto (fun t => c t s) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete ((hCauchy {s} isCompact_singleton).cauchySeq rfl)
  choose c₀ hc₀ using hlimit
  have hloc : TendstoLocallyUniformlyOn c c₀ atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    exact (hCauchy K hK).tendstoUniformlyOn_of_tendsto fun s _ => hc₀ s
  have hdiff : Differentiable ℂ c₀ := by
    rw [← differentiableOn_univ]
    exact differentiableOn_of_tendstoLocallyUniformlyOn_pi (r + 1) isOpen_univ hloc
      (Eventually.of_forall fun t => (hcd t).differentiableOn)
  have hflat (t : ℕ) : IsKPComplexFlatFamily k (Gt t) := by
    refine ⟨fun s => (hGmem t s).1, fun s s' κ hκ => ?_⟩
    obtain ⟨y, rfl⟩ := hunit κ hκ
    rw [hGunit, hGunit]
  refine ⟨w, Gt, c, c₀, ?_, hflat, hGmem, ?_, hcd, hcJ, hc₀, hdiff, fun s hs => ?_⟩
  · intro u
    have hev : Continuous (fun f : C(U (r + 1), ℂ) => f 1) := by fun_prop
    have ht := (hev.tendsto u).comp
      (tendsto_leftConvolution μ hCp hPos hMass hMom' hRight u)
    apply ht.congr'
    filter_upwards with t
    change leftConvolution μ (w t) u 1 = _
    simp only [hRight, one_mul]
    rfl
  · intro t s x
    obtain ⟨a, z, κ, hκ, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
    obtain ⟨y, rfl⟩ := hunit κ hκ
    rw [((hflat t).1 s).2 a z, hGunit]
    change _ * leftConvolution μ (w t) Φ y = _
    rw [hRight, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    have he : (Unitary.toUnits y : G (r + 1)) * Unitary.toUnits b = Unitary.toUnits (y * b) :=
      Units.ext rfl
    rw [mul_assoc (_ * (_ : G (r + 1))) _ _, (hF.1 s).2 a z, he,
      hF.2 s 0 _ (show Unitary.toUnits (y * b) ∈ unitaryCompact ℂ (r + 1) from (y * b).2)]
    exact mul_left_comm _ _ _
  -- identification with the Jacquet integral at dominant parameters
  have hconv : Tendsto (fun t => c t s) atTop
      (𝓝 (kpComplexCoordinateJacquetIntegral (F s))) := by
    have hΦlim := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_leftConvolution μ hCp hPos hMass hMom' hRight Φ)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun t => ‖leftConvolution μ (w t) Φ - Φ‖ * jacquetMajorantIntegral s)
        atTop (𝓝 0) := by
      simpa using hΦlim.mul_const (jacquetMajorantIntegral s)
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hzero
    rw [hcJ t s hs, ← kpComplexCoordinateJacquetIntegral_sub hs (hGmem t s).1 (hF.1 s)]
    refine norm_kpComplexCoordinateJacquetIntegral_le hs (sub_mem (hGmem t s).1 (hF.1 s))
      fun κ hκ => ?_
    obtain ⟨κ', rfl⟩ := hunit κ hκ
    rw [Pi.sub_apply, hGunit, hF.2 s 0 _ hκ]
    exact ContinuousMap.norm_coe_le_norm (leftConvolution μ (w t) Φ - Φ) κ'
  exact tendsto_nhds_unique (hc₀ s) hconv

/-- The reduction in rank `r + 1`. -/
theorem kpComplexJacquetEntireContinuation_succ
    (hSB : KPComplexJacquetContinuationSeminormBoundStatement) (k : Fin (r + 1) → ℤ)
    (F : (Fin (r + 1) → ℂ) → G (r + 1) → ℂ) (hF : IsKPComplexFlatFamily k F) :
    ∃ c : (Fin (r + 1) → ℂ) → ℂ, Differentiable ℂ c ∧
      ∀ s ∈ kpComplexDominantRegion (r + 1), c s = kpComplexCoordinateJacquetIntegral (F s) := by
  obtain ⟨_, _, _, c, _, _, _, _, _, _, _, hd, he⟩ :=
    kpComplexJacquetApproximation_succ hSB k F hF
  exact ⟨c, hd, he⟩

/-- **Reduction.** The seminorm bound for the compact-finite flat families implies the entire
continuation of the Jacquet integral in every flat family. -/
theorem kpComplexJacquetEntireContinuation_of_seminormBound
    (hSB : KPComplexJacquetContinuationSeminormBoundStatement) :
    KPComplexJacquetEntireContinuationStatement := by
  intro r k F hF
  cases r with
  | zero =>
    refine ⟨fun s => kpComplexCoordinateJacquetIntegral (F s), ?_, fun s _ => rfl⟩
    have hc : (fun s : Fin 0 → ℂ => kpComplexCoordinateJacquetIntegral (F s)) =
        fun _ => kpComplexCoordinateJacquetIntegral (F 0) :=
      funext fun s => by rw [Subsingleton.elim s 0]
    rw [hc]
    exact differentiable_const _
  | succ r => exact kpComplexJacquetEntireContinuation_succ hSB k F hF

end Langlands.KazhdanPatterson
