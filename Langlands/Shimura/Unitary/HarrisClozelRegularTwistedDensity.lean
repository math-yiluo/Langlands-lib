import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.Unitary.HarrisClozelRealAssociatedStableMatching
import Langlands.Shimura.Unitary.HarrisClozelRationalSignExpansion
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Trace-normalized measures for arbitrary regular twisted norms at a real place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Shimura.ClozelRealPlace Langlands.RealReductive
open Langlands.RealReductive.UnitaryEulerPoincare Langlands.LinearLieGroup

namespace Langlands.Shimura.HarrisClozel

open private mem_twistedCentralizerLie_iff commute_norm_of_mem_twistedCentralizerLie from
  Langlands.Shimura.Unitary.HarrisClozelRegularRealNorm

attribute [local instance] complexGroup_borelSpace productMatricesNormedRing
  productMatricesNormedAlgebra productMatrices_completeSpace
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

/-- Invariance of the real part of the trace under the matrix involution. -/
def PreservesRealMatrixTrace : Prop :=
  ∀ X : MatrixAlgebra n, (Matrix.trace (σ X ())).re = (Matrix.trace (X ())).re

theorem preservesRealMatrixTrace_of_signature {p : ℕ}
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) :
    PreservesRealMatrixTrace σ := by
  intro X
  rw [hσ, Matrix.trace_mul_comm, ← mul_assoc, signatureMatrix_sq, one_mul,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

variable (δ : ComplexGroup n)
private local instance : NormedAlgebra ℚ (MatrixAlgebra n) :=
  NormedAlgebra.restrictScalars ℚ ℝ _


/-- The twisted centralizer has exponential Lie algebra given by the skew equation
for the twisted anti-automorphism. -/
theorem isExpLieAlgebra_twistedCentralizer :
    IsExpLieAlgebra (twistedCentralizer σ.inverseUnits δ) (twistedCentralizerLie σ δ) := by
  let T := σ.twistLinear δ
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have he (X : MatrixAlgebra n) : T (NormedSpace.exp X) = NormedSpace.exp (T X) := by
    simp only [T, AlgebraInvolution.twistLinear_apply, involution_apply_exp,
      NormedSpace.exp_units_conj]
  refine ⟨fun X hX => ?_, ?_⟩
  · refine (σ.mem_twistedCentralizer_iff_norm δ _).mpr ⟨?_, ?_⟩
    · exact Commute.units_of_val (commute_norm_of_mem_twistedCentralizerLie σ hX).exp_left
    · change NormedSpace.exp X * T (NormedSpace.exp X) = 1
      rw [he, show T X = -X from (mem_twistedCentralizerLie_iff σ δ X).mp hX,
        exp_mul_exp_neg]
  · let S := (expPartialHomeomorph (MatrixAlgebra n)).source
    refine ⟨S ∩ T ⁻¹' S ∩ Neg.neg ⁻¹' S, ?_, ?_, fun _ hx => hx.1.1, ?_⟩
    · have hS := (expPartialHomeomorph (MatrixAlgebra n)).open_source
      exact (hS.inter (hS.preimage hT)).inter (hS.preimage continuous_neg)
    · have h0 := zero_mem_expPartialHomeomorph_source (MatrixAlgebra n)
      exact ⟨⟨h0, show T 0 ∈ S by rw [map_zero]; exact h0⟩,
        show -(0 : MatrixAlgebra n) ∈ S by rw [neg_zero]; exact h0⟩
    · rintro X ⟨⟨-, hTX⟩, hnX⟩ hG
      have hm : NormedSpace.exp X * T (NormedSpace.exp X) = 1 :=
        ((σ.mem_twistedCentralizer_iff_norm δ _).mp hG).2
      rw [he] at hm
      apply (mem_twistedCentralizerLie_iff σ δ X).mpr
      apply (expPartialHomeomorph (MatrixAlgebra n)).injOn hTX hnX
      change NormedSpace.exp (T X) = NormedSpace.exp (-X)
      calc
        _ = (NormedSpace.exp (-X) * NormedSpace.exp X) * NormedSpace.exp (T X) := by
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)),
            neg_add_cancel, NormedSpace.exp_zero, one_mul]
        _ = _ := by rw [mul_assoc, hm, mul_one]

/-- Nondegeneracy of the trace form on the skew part of the regular norm commutant. -/
theorem nondegenerate_twistedCentralizerLie (hσ : PreservesRealMatrixTrace σ)
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ)) :
    ((productMatrixTraceForm (I := Unit) (n := n)).restrict
      (twistedCentralizerLie σ δ)).Nondegenerate := by
  let T := σ.twistLinear δ
  have ht (Z : MatrixAlgebra n) : (Matrix.trace (T Z ())).re = (Matrix.trace (Z ())).re := by
    exact (congrArg Complex.re (Matrix.trace_units_conj (MulEquiv.piUnits δ ())
      (σ Z ()))).trans (hσ Z)
  have tm (X Y : MatrixAlgebra n) : T (X * Y) = T Y * T X := by
    simp only [T, AlgebraInvolution.twistLinear_apply, σ.apply_mul, mul_assoc,
      Units.inv_mul_cancel_left]
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  have hx : T X.val = -X.val := (mem_twistedCentralizerLie_iff σ δ _).mp X.property
  have hc := commute_norm_of_mem_twistedCentralizerLie σ X.property
  apply Subtype.ext
  funext i
  cases i
  refine eq_zero_of_re_trace_mul_commutant (matrixOf (σ.twistedNorm δ))
    (isSemisimple_toLin'_of_nodup (Polynomial.nodup_roots hr)) (X.val ()) (congrFun hc.eq ()) ?_
  intro y hy
  let Y : MatrixAlgebra n := fun _ => y
  have hY : Y ∈ σ.normCentralizer δ := by
    rw [AlgebraInvolution.mem_normCentralizer_iff]
    show Y * _ = _ * Y
    funext j
    cases j
    exact hy.eq
  have hs : T (T Y) = Y := congrArg Subtype.val
    ((σ.normCentralizerInvolution δ).apply_apply ⟨Y, hY⟩)
  have hm : Y - T Y ∈ twistedCentralizerLie σ δ := by
    rw [mem_twistedCentralizerLie_iff]
    change T (Y - T Y) = _
    rw [map_sub, hs, neg_sub]
  have hz := hX ⟨_, hm⟩
  change productMatrixTraceForm X.val (Y - T Y) = 0 at hz
  rw [productMatrixTraceForm_apply, Fintype.sum_unique] at hz
  have hflip : (Matrix.trace (X.val () * T Y ())).re = -(Matrix.trace (X.val () * y)).re := by
    have h := ht (X.val * T Y)
    rw [tm, hs, hx, mul_neg] at h
    rw [← show _ = (Matrix.trace (X.val () * T Y ())).re from h]
    change (Matrix.trace (-(y * X.val ()))).re = _
    rw [Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
  change (Matrix.trace (X.val () * (y - T Y ()))).re = 0 at hz
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hflip] at hz
  linarith

/-- Trace-normalized measures and a compatible quotient for a regular twisted norm. -/
theorem complexPlaceTwistedData_of_regular (hσ : PreservesRealMatrixTrace σ)
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (μG : Measure (ComplexGroup n)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] :
    ComplexPlaceTwistedData σ μG δ := by
  have : LocallyCompactSpace (ComplexGroup n) := complexGroup_locallyCompactSpace
  have : SecondCountableTopology (ComplexGroup n) := complexGroup_secondCountableTopology
  have hc := isClosed_twistedCentralizer _ (continuous_inverseUnits σ) δ
  let : LocallyCompactSpace (twistedCentralizer σ.inverseUnits δ) := hc.locallyCompactSpace
  obtain ⟨μC, hC, hR, hd⟩ := exists_hasTraceDensity_of_isExpLieAlgebra
    (isExpLieAlgebra_twistedCentralizer σ δ) (ContinuousMulEquiv.refl _)
    (nondegenerate_twistedCentralizerLie σ δ hσ hr) one_pos
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have : μC.Regular := regular_of_isClosed_subgroup hc μC
  obtain ⟨ν, hν⟩ := compatibleMeasureExists _ hc μG μC
  exact ⟨hr, μC, hC, hR, ν, 1, hν, (hasTraceDensity_iff _ _ _ _).mpr hd⟩

end Langlands.Shimura.HarrisClozel
