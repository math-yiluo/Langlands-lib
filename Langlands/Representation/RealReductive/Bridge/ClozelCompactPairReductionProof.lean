import Langlands.Representation.RealReductive.Bridge.ClozelCompactPairReductionStatement
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignUnitary
import Langlands.Shimura.Unitary.HarrisCompactPlaceAction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
  Langlands.QuotientIntegration Langlands.Representation.GLHighestWeight
  MeasureTheory UnitaryEulerPoincare
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

private theorem continuous_model (m : ℕ) (κ : Fin (m + 1) → ℤ) :
    Continuous (modelHom κ) := by
  refine (continuous_hwTwist (modelExp κ) (modelShift κ)).comp ?_
  apply continuous_pi
  intro i
  exact Units.continuous_iff.mpr ⟨(continuous_apply i).comp Units.continuous_val,
    (continuous_apply i).comp (Units.continuous_val.comp continuous_inv)⟩

open scoped Matrix.Norms.L2Operator in
private theorem elliptic_compact {n : ℕ} (u : (compactInvolution n).unitary) :
    ClozelRealPlace.IsElliptic (u : ComplexGroup n) := by
  intro z hz
  let eval := Pi.evalRingHom (fun _ : Unit => Matrix (Fin n) (Fin n) ℂ) ()
  have hi : IsUnit (matrixOf (u : ComplexGroup n)) := (Units.map eval.toMonoidHom u.val).isUnit
  have hu : matrixOf (u : ComplexGroup n) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    apply hi.mem_unitary_iff_mul_star_self.mpr
    rw [← signatureAdjoint_self_apply n]
    exact congrFun (((compactInvolution n).mem_unitary_iff _).mp u.property) ()
  exact spectrum.norm_eq_one_of_unitary hu
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz))

set_option maxHeartbeats 1000000 in
theorem clozelCompactPairReduction : ClozelCompactPairReductionStatement := by
  intro n htest hn κ hκ W _ _ ξK ξ hW hi hw hd μG μU hG hU
  have hσ (X : MatrixAlgebra n) : compactInvolution n X () =
      signatureMatrix n n * star (X ()) * signatureMatrix n n := rfl
  obtain ⟨φ, hφ, hb, ht, hassoc⟩ := htest hn n le_rfl (.inl rfl) (compactInvolution n) hσ
    κ hκ W ξK ξ hW hi hw hd μG hG
  refine ⟨φ, hφ, hb, ht, ?_⟩
  have : CompactSpace (compactInvolution n).unitary := by
    have hc := (clozelCompactUnitary n).isCompact_maximalCompact
    rw [clozelCompactUnitary_maximalCompact] at hc
    exact isCompact_univ_iff.mp hc
  let f := fun u => LinearMap.trace ℂ W (ξK u) / ((μU Set.univ).toReal : ℂ)
  have hf : Continuous f := by
    apply Continuous.div_const
    cases n with
    | zero => omega
    | succ m =>
      simp_rw [trace_eq_modelHom_unitary _ hσ κ ξK ξ hi hw hd]
      have hc := Units.continuous_val.comp ((continuous_model m κ).comp
        (continuous_subtype_val (p := fun g => g ∈ (compactInvolution (m + 1)).unitary)))
      exact continuous_finsetSum _ fun i _ => hc.matrix_elem i i
  have ho : ∀ γ : (compactInvolution n).unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
      ClozelRealPlace.IsElliptic (γ : ComplexGroup n) → ∀ (c : ℝ)
      (O : ClozelRealPlace.OrbitMeasures μU (twistedCentralizer (MonoidHom.id _) γ)
        (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
        (ClozelRealPlace.unitaryCentralizerLie (compactInvolution n) ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
      ((O.centralizer Set.univ).toReal : ℂ) * orbitalIntegral γ O.quotient f =
        LinearMap.trace ℂ W (ξK γ) := by
    intro γ _ _ c O
    have := O.haar
    have := O.rightInvariant
    have hm := O.compatible.integral_formula (fun _ => f γ) continuous_const
      (HasCompactSupport.of_compactSpace _)
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [← integral_const_mul]
    refine Eq.trans ?_ (hm.trans ?_)
    · apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [twistedOrbitFunction_mk, quotientAverage_mk, integral_const, Complex.real_smul]
        dsimp only [f, MonoidHom.id_apply, Measure.real]
        rw [map_mul ξK, map_mul ξK, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ξK, mul_inv_cancel,
          map_one ξK, one_mul]
    · rw [integral_const, Complex.real_smul]
      have hμ : ((μU Set.univ).toReal : ℂ) ≠ 0 := by
        exact_mod_cast (measureReal_univ_pos (μ := μU)).ne'
      exact mul_div_cancel₀ _ hμ
  have ha := (hassoc μU hU f hf (HasCompactSupport.of_compactSpace _)
    (fun γ _ he => (he (elliptic_compact γ)).elim) ho).1
  simpa only [Nat.sub_self, mul_zero, pow_zero, Nat.choose_self, Nat.cast_one, div_one, one_mul]
    using ha

end Langlands.RealReductive.Bridge
