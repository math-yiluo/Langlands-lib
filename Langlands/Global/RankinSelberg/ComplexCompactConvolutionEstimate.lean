import Langlands.Global.RankinSelberg.ComplexCompactPhaseAverage
import Langlands.Global.RankinSelberg.ComplexStandardCompactDirac
import Langlands.Representation.Archimedean.UnitaryPolynomialLipschitz

/-! # Convolution by the complex compact Dirac family -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open ComplexStandardCompactBanach (compactRestriction translate)
open UnitaryFinitePolynomial

variable {n : ℕ}
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

private theorem inv_mem_degreeLE {d : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n d) :
    (fun x => f x⁻¹) ∈ degreeLE n d := by
  let precomp : (U n → ℂ) →ₐ[ℂ] (U n → ℂ) :=
    AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ : U n => ℂ) x⁻¹
  have hspan : (linearSpan n).map precomp.toLinearMap ≤ linearSpan n := by
    rw [linearSpan, Submodule.map_sup, Submodule.map_one, Submodule.map_span]
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩, rfl⟩
    · have hcoord : precomp (coord n (Sum.inl (i, j))) = (coord n (Sum.inr (j, i)) : U n → ℂ) := by
        funext x
        change coord n (Sum.inl (i, j)) x⁻¹ = coord n (Sum.inr (j, i)) x
        simp only [coord_inl_apply, coord_inr_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_apply]
      change precomp (coord n (Sum.inl (i, j))) ∈ _
      rw [hcoord]
      exact coord_mem_linearSpan (Sum.inr (j, i))
    · have hcoord : precomp (coord n (Sum.inr (i, j))) = (coord n (Sum.inl (j, i)) : U n → ℂ) := by
        funext x
        change coord n (Sum.inr (i, j)) x⁻¹ = coord n (Sum.inl (j, i)) x
        simp only [coord_inl_apply, coord_inr_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_apply,
          star_star]
      change precomp (coord n (Sum.inr (i, j))) ∈ _
      rw [hcoord]
      exact coord_mem_linearSpan (Sum.inl (j, i))
  have hpow : (degreeLE n d).map precomp.toLinearMap ≤ degreeLE n d := by
    rw [degreeLE, Submodule.map_pow]
    exact pow_le_pow_left' hspan d
  exact hpow ⟨f, hf, rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
private theorem exists_rowSum_lipschitz (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (f : C(U n, ℂ)), f ∈ continuousDegree n d →
      ∀ x y : U n, ‖f x - f y‖ ≤ K * (1 + (d : ℝ)) ^ 2 * ‖f‖ * ‖x.val - y.val‖ := by
  obtain ⟨K, hK, hKlip⟩ := unitaryPolynomialLipschitz n
  let toEuclidean : Mat n →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).toAlgEquiv.toLinearMap
  let L := toEuclidean.toContinuousLinearMap
  have hL (X : Mat n) : L X = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) X := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  refine ⟨K * ‖L‖, mul_nonneg hK.le (norm_nonneg L), fun d f hf x y => ?_⟩
  calc
    _ ≤ K * (1 + (d : ℝ)) ^ 2 * ‖f‖ * ‖L (x.val - y.val)‖ := by
      simpa only [hL, Matrix.cstar_norm_def] using hKlip d f hf y x
    _ ≤ K * (1 + (d : ℝ)) ^ 2 * ‖f‖ * (‖L‖ * ‖x.val - y.val‖) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
    _ = _ := by ring

private def convolutionTest (f : C(U n, ℂ)) (z : U n) : C(U n, ℂ) :=
  f.comp ⟨fun k => k⁻¹ * z, continuous_inv.mul continuous_const⟩

private theorem convolutionTest_mem_continuousDegree {d : ℕ} {f : C(U n, ℂ)}
    (hf : f ∈ continuousDegree n d) (z : U n) :
    convolutionTest f z ∈ continuousDegree n d :=
  mem_continuousDegree.mpr (inv_mem_degreeLE (right_mem_degreeLE (mem_continuousDegree.mp hf) z))

private theorem norm_convolutionTest_le (f : C(U n, ℂ)) (z : U n) : ‖convolutionTest f z‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun k => f.norm_coe_le_norm (k⁻¹ * z)

private theorem phaseAverage_convolutionTest_one (ds : List ComplexCharacterData)
    {f : C(U n, ℂ)} (hf : IsPhaseCovariant ds f) (z : U n) :
    phaseAverage ds (convolutionTest f z) 1 = f z := by
  apply phaseAverage_apply_of_forall
  intro a
  have h := (hf a ((ComplexPrincipalSeriesExtension.phaseMatrix a)⁻¹ * z)).symm
  simpa only [convolutionTest, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one,
    mul_inv_cancel_left] using h

theorem translatedProfile_phaseCovariant (ds : List ComplexCharacterData) (c : ℂ)
    (g : Langlands.GeneralLinear n ℂ) (ξ : complexStandardModule n ds) :
    IsPhaseCovariant ds (translatedProfile ds c g ξ) := by
  intro a x
  change c * compactRestriction ds (translate ds g ξ) (_ * x) =
    phaseCharacter ds a * (c * compactRestriction ds (translate ds g ξ) x)
  rw [compactRestriction_phaseCovariant ds (translate ds g ξ) a x]
  ring

/-- In the unitary degree filtration the compact Dirac family approximates the identity
with relative error at most a constant times `(1 + d)² / t`. -/
def ComplexCompactConvolutionEstimateStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData),
    ∃ ξ : complexStandardModule n ds,
      ξ.val ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ))
        (unitaryCompact ℂ n) ∧
      ∃ (A : ℝ) (N : ℕ) (b : ℝ → ℂ), 0 < A ∧ ∀ t : ℝ, 1 ≤ t →
        Langlands.Archimedean.unitHeight (A := Mat n) (scaleElement n t) ≤ A * t ^ N ∧ ‖b t‖ ≤ A * t ^ N ∧
        ∀ (d : ℕ) (f : C(U n, ℂ)), f ∈ continuousDegree n d → IsPhaseCovariant ds f →
          ‖leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) (translatedProfile ds (b t) (scaleElement n t) ξ) f - f‖
            ≤ A * t⁻¹ * (1 + (d : ℝ)) ^ 2 * ‖f‖

theorem complexCompactConvolutionEstimate : ComplexCompactConvolutionEstimateStatement := by
  intro n ds
  obtain ⟨ξ, hξ, C, N, b, hC, hDirac⟩ := complexStandardCompactDirac n ds
  obtain ⟨K, hK, hLipschitz⟩ := exists_rowSum_lipschitz n
  let A := C * (1 + K)
  have hCA : C ≤ A := le_mul_of_one_le_right hC.le (by linarith)
  refine ⟨ξ, hξ, A, N, b, hC.trans_le hCA, fun t ht => ?_⟩
  obtain ⟨hheight, hb, htest⟩ := hDirac t ht
  refine ⟨hheight.trans (by gcongr), hb.trans (by gcongr), fun d f hfd hfphase => ?_⟩
  let κ := translatedProfile ds (b t) (scaleElement n t) ξ
  have hκ : IsPhaseCovariant ds κ := translatedProfile_phaseCovariant ds _ _ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  let ψ := phaseAverage ds (convolutionTest f z)
  have hψd : ψ ∈ continuousDegree n d :=
    phaseAverage_mem_continuousDegree ds (convolutionTest_mem_continuousDegree hfd z)
  have hψnorm : ‖ψ‖ ≤ ‖f‖ :=
    (norm_phaseAverage_le ds (convolutionTest f z)).trans (norm_convolutionTest_le f z)
  have hz : ψ 1 = f z := phaseAverage_convolutionTest_one ds hfphase z
  have hpair : leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) κ f z = ∫ k, κ k * ψ k ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n := by
    rw [leftConvolution_apply, integral_mul_phaseAverage ds κ (convolutionTest f z) hκ]
    rfl
  let D := (1 + (d : ℝ)) ^ 2
  let L := K * D * ‖f‖
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hLip (x y : U n) : ‖ψ x - ψ y‖ ≤ L * ‖x.val - y.val‖ :=
    (hLipschitz d ψ hψd x y).trans (by dsimp [L, D]; gcongr)
  have hsum : ‖ψ‖ + L ≤ (1 + K) * D * ‖f‖ := by
    calc
      _ ≤ ‖f‖ + L := add_le_add_left hψnorm L
      _ ≤ D * ‖f‖ + L := add_le_add_left (le_mul_of_one_le_left (norm_nonneg f) hD) L
      _ = _ := by dsimp [L]; ring
  change ‖leftConvolution (Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) κ f z - f z‖ ≤ _
  rw [hpair, ← hz]
  calc
    _ ≤ C * t⁻¹ * (‖ψ‖ + L) :=
      htest ψ L (by dsimp [L, D]; positivity)
        (degreeLE_le_polynomialFunctions d (mem_continuousDegree.mp hψd))
        (phaseAverage_covariant ds _) hLip
    _ ≤ C * t⁻¹ * ((1 + K) * D * ‖f‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [A, D]; ring

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
