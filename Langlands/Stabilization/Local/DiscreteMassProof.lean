import Langlands.Stabilization.Local.DiscreteMass
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Multiplicity domination on the canonical automorphic quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.GroupScheme Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.DiscreteMass

private theorem trace_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H)
    (ht : ∀ x, ‖T x‖ = ‖x‖) : ‖operatorTrace T‖ ≤ (Module.finrank ℂ H : ℝ) := by
  let b := stdOrthonormalBasis ℂ H
  rw [operatorTrace_eq_sum_diagonal b]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℂ H), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [ht, b.norm_eq_one, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (b i) (T (b i))
    _ = _ := by simp

private theorem trace_phase {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (T S : H →L[ℂ] H)
    (c : Circle) (h : ∀ x, S x = (c : ℂ)⁻¹ • T x) :
    ‖operatorTrace S‖ = ‖operatorTrace T‖ := by
  let b := stdOrthonormalBasis ℂ H
  rw [operatorTrace_eq_sum_diagonal b, operatorTrace_eq_sum_diagonal b]
  simp only [h, inner_smul_right, ← Finset.mul_sum, norm_mul, norm_inv, Circle.norm_coe,
    inv_one, one_mul]

private theorem separate {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (k n : ℕ) :
    C / (1 + a + b) ^ (k + n) ≤ C / (1 + a) ^ k * ((1 + b) ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, div_div, pow_add]
  apply div_le_div_of_nonneg_left hc (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
    (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity) (by positivity)

private theorem decay {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] :
    ∃ n : ℕ, Integrable (fun p : A => ((1 + ‖p‖) ^ n)⁻¹) := by
  let n := Module.finrank ℝ A + 1
  have hn : (Module.finrank ℝ A : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
  refine ⟨n, ?_⟩
  have h : Integrable (fun p : A => (1 + ‖p‖) ^ (-(n : ℝ))) := integrable_one_add_norm hn
  apply h.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖p‖), Real.rpow_natCast]

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F M} {L : AdelicDiscreteModel D}
  {f : AdelicGroupPoints F M → ℂ}

private theorem bicommutant (L : AdelicDiscreteModel D) (hf : Integrable f Measure.haar)
    (p : L.A) : IsInBicommutant L.B.action (L.B.integrated hf p) := by
  intro Y hy
  apply ContinuousLinearMap.ext
  intro x
  have ht := L.B.integrable_test hf p
  have hi : Integrable (fun g => L.B.test f p g • L.B.action g x) Measure.haar := by
    refine (ht.norm.mul_const ‖x‖).mono' (ht.aestronglyMeasurable.smul (L.B.orbit x)) ?_
    exact Filter.Eventually.of_forall fun g => by rw [norm_smul, L.B.norm_action]
  change L.B.integrated hf p (Y x) = Y (L.B.integrated hf p x)
  rw [NormalizedDiscrete.Datum.integrated, integratedOperator_apply, integratedOperator_apply]
  refine Eq.trans ?_ (Y.integral_comp_comm hi)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    dsimp only
    rw [map_smul, hy]

private theorem factor (fixed : FixedIsotypicTraceStatement.{0,0}) (π : Fixed L)
    (hf : Integrable f Measure.haar) (p : L.A) (h : IsTraceClass (π.whole hf p)) :
    IsTraceClass (π.single hf p) ∧ π.value hf p = π.z * π.character hf p := by
  have hx := fixed L.B.action L.B.norm_action _ _ L.B.U L.B.covariance _
    (bicommutant L hf p) π.P π.A π.cov h
  exact ⟨hx.1, hx.2.2.trans (mul_comm _ _)⟩

private theorem bounded (tw : MultiplicityTwistStatement.{0,0}) (π : Fixed L) :
    ‖π.z‖ ≤ (π.m : ℝ) ∧ ∀ A h, ‖(π.change A h).z‖ = ‖π.z‖ := by
  have h := (tw L.B.action L.B.norm_action _ _ L.B.U L.B.covariance π.P).2 π.A π.cov
  refine ⟨trace_bound _ h.1, ?_⟩
  intro A hA
  obtain ⟨c, _, hc⟩ := h.2.2 A hA
  exact trace_phase _ _ c hc

theorem discreteMass : Statement := by
  intro fixed tw F _ _ M _ _ _ D L
  refine ⟨fun π => ⟨(bounded tw π).1, (bounded tw π).2, fun hf p => factor fixed π hf p⟩, ?_⟩
  intro I π r hr k hcount
  have hz : Summable (fun i => ‖(π i).z‖ / (1 + r i) ^ k) := by
    refine Summable.of_nonneg_of_le (fun i => by have := hr i; positivity) ?_ hcount
    intro i
    exact div_le_div_of_nonneg_right (bounded tw (π i)).1 (by have := hr i; positivity)
  refine ⟨hz, ?_⟩
  intro f hf ht hm hrapid
  have eq (i : I) : (π i).value hf = fun p => (π i).z * (π i).character hf p :=
    funext fun p => (factor fixed (π i) hf p (ht i p)).2
  obtain ⟨n, hn⟩ := decay (A := L.A)
  obtain ⟨C, hc, he⟩ := hrapid (k + n)
  let a := fun i => ‖(π i).z‖ / (1 + r i) ^ k * C
  let g := fun p : L.A => ((1 + ‖p‖) ^ n)⁻¹
  have ha : Summable a := hz.mul_right C
  have bound (i : I) (p : L.A) : ‖(π i).value hf p‖ ≤ a i * g p := by
    rw [eq i, norm_mul]
    refine (mul_le_mul_of_nonneg_left ((he i p).trans
      (separate (hr i) (norm_nonneg p) hc k n)) (norm_nonneg _)).trans_eq ?_
    dsimp only [a, g]
    ring
  have hi (i : I) : Integrable ((π i).value hf) := by
    refine (hn.const_mul (a i)).mono' ?_ (Filter.Eventually.of_forall (bound i))
    rw [eq i]
    exact (hm i).const_mul _
  refine ⟨hi, fun p => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => bound i p) (ha.mul_right (g p)), ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    ?_ (ha.mul_right (∫ p, g p))
  intro i
  rw [← integral_const_mul]
  exact integral_mono (hi i).norm (hn.const_mul (a i)) (bound i)

end Langlands.Stabilization.Local.DiscreteMass
