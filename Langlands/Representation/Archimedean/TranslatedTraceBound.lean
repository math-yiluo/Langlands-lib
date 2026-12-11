import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Archimedean.DixmierMalliavin
import Langlands.Representation.Archimedean.HarishChandraCompactFiniteTestTrace
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterNormalization

/-! # Bounds for traces of translated smooth tests -/

noncomputable section

open Filter MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean

private theorem traceClass_mul_trace_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsTraceClass A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : H →L[ℂ] H, ‖operatorTrace (A * S)‖ ≤ B * ‖S‖ := by
  obtain ⟨U, V, hU, hV, hAeq⟩ := traceClassFactorization H A hA
  obtain ⟨κ, d, _⟩ := exists_hilbertBasis ℂ H
  have hs (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
      Summable (fun i : κ => ‖T (d i)‖ ^ 2) := by
    obtain ⟨ι, b, hb⟩ := hT
    exact (hilbertSchmidtBasisIndependence H H ι κ T b d).1.mp hb
  let c (i : κ) := ‖U (d i)‖ ^ 2 + ‖V.adjoint (d i)‖ ^ 2
  have hc : Summable c := (hs U hU).add (hs V.adjoint (isHilbertSchmidt_adjoint V hV))
  refine ⟨∑' i, c i, tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)), fun S => ?_⟩
  have hcyc := operatorTraceCyclicity H H A S (ContinuousLinearMap.id ℂ H) hA
  have hsame : operatorTrace (A.comp S) = operatorTrace (S.comp A) := by
    simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using hcyc.2.2.symm
  have h := hilbertSchmidtProductTrace H H κ κ (S.comp U) V d d
    (isHilbertSchmidt_postcomp U S hU) hV
  have htr : operatorTrace (A * S) = ∑' i : κ, ⟪V.adjoint (d i), S (U (d i))⟫_ℂ := by
    change operatorTrace (A.comp S) = _
    rw [hsame, (operatorTraceBasis H _ κ d (isTraceClass_postcomp A S hA)).2]
    rw [hAeq, ← ContinuousLinearMap.comp_assoc, ← h.2.2]
    simp only [traceIn, ContinuousLinearMap.comp_apply, V.adjoint_inner_left]
  have hdiag : Summable (fun i : κ => ‖⟪V.adjoint (d i), S (U (d i))⟫_ℂ‖) := by
    simpa only [ContinuousLinearMap.comp_apply, V.adjoint_inner_left] using h.1
  rw [htr]
  refine (norm_tsum_le_tsum_norm hdiag).trans ?_
  rw [← hc.tsum_mul_right ‖S‖]
  refine hdiag.tsum_le_tsum (fun i => ?_) (hc.mul_right ‖S‖)
  calc
    ‖⟪V.adjoint (d i), S (U (d i))⟫_ℂ‖ ≤ ‖V.adjoint (d i)‖ * ‖S (U (d i))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖V.adjoint (d i)‖ * (‖S‖ * ‖U (d i)‖) :=
      mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
    _ = (‖V.adjoint (d i)‖ * ‖U (d i)‖) * ‖S‖ := by ring
    _ ≤ c i * ‖S‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [c]
      nlinarith [sq_nonneg (‖V.adjoint (d i)‖ - ‖U (d i)‖),
        mul_nonneg (norm_nonneg (V.adjoint (d i))) (norm_nonneg (U (d i)))]

private theorem operatorTrace_sum_of_traceClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (s : Finset ι)
    (T : ι → H →L[ℂ] H) (hT : ∀ i, IsTraceClass (T i)) :
    operatorTrace (∑ i ∈ s, T i) = ∑ i ∈ s, operatorTrace (T i) := by
  classical
  suffices IsTraceClass (∑ i ∈ s, T i) ∧
      operatorTrace (∑ i ∈ s, T i) = ∑ i ∈ s, operatorTrace (T i) from this.2
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, operatorTrace_zero] using
      And.intro (isTraceClass_zero (E := H)) (rfl : (0 : ℂ) = 0)
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨isTraceClass_add _ _ (hT i) ih.1, (operatorTrace_add _ _ (hT i) ih.1).trans
        (congrArg (operatorTrace (T i) + ·) ih.2)⟩

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

local notation "I" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction I G
local notation "op" => π.integratedAction I μ

private theorem integratedAction_gardingKernelConvolution (f g : Test) :
    op (show Test from gardingKernelConvolution (A := E) μ
      ⟨f.val, f.contMDiff, f.hasCompactSupport⟩ ⟨g.val, g.contMDiff, g.hasCompactSupport⟩) =
      op f * op g := by
  let F : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨f.val, f.contMDiff.continuous⟩, f.hasCompactSupport⟩
  let L : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨g.val, g.contMDiff.continuous⟩, g.hasCompactSupport⟩
  let c : Test := show Test from gardingKernelConvolution (A := E) μ
    ⟨f.val, f.contMDiff, f.hasCompactSupport⟩ ⟨g.val, g.contMDiff, g.hasCompactSupport⟩
  let R : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨c.val, c.contMDiff.continuous⟩, c.hasCompactSupport⟩
  have h := integratedCompactSupportAction_convolution π.action π.continuous_action μ F L R
    (fun _ => rfl)
  ext v
  exact DFunLike.congr_fun h v

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {ρ : G →* 𝔸ˣ}

private theorem exists_integratedAction_product_sum
    (hρ : LinearLieGroup.IsClosedLinearRealization I ρ) (f : Test) :
    ∃ (n : ℕ) (u v : Fin n → Test), op f = ∑ i, op (u i) * op (v i) := by
  obtain ⟨n, u, v, _, h⟩ := exists_eq_sum_gardingKernelConvolution hρ μ
    (univ_mem : Set.univ ∈ 𝓝 (1 : G)) (show smoothCompactKernels E G from f)
  let u' : Fin n → Test := fun i => ⟨(u i).val, (u i).property⟩
  let v' : Fin n → Test := fun i => ⟨(v i).val, (v i).property⟩
  refine ⟨n, u', v', ?_⟩
  let c (i : Fin n) : Test := show Test from gardingKernelConvolution μ (u i) (v i)
  have h' : f = ∑ i, c i := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using congrArg Subtype.val h
  change π.integratedActionLinear I μ f = _
  rw [h', map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    integratedAction_gardingKernelConvolution π μ (u' i) (v' i)

/-- Bounds for sandwich operators on a given family of translates imply the same
weight bound on traces against each fixed smooth compactly supported test. -/
def TranslatedTraceBoundStatement : Prop :=
  have := ‹FiniteDimensional ℝ 𝔸›;
  have := ‹CompleteSpace 𝔸›;
  have := ‹LocallyCompactSpace G›;
  have := ‹IsTopologicalGroup G›;
  LinearLieGroup.IsClosedLinearRealization I ρ →
  (∀ f : Test, IsTraceClass (op f)) →
  ∀ (ι : Type*) (a : ι → G) (w : ι → ℝ),
    (∀ f g : Test, ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      ‖op f * π.action (a i) * op g‖ ≤ B * w i) →
    ∀ f : Test, ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      ‖operatorTrace (op (leftTranslateManifoldTest I (a i) f))‖ ≤ B * w i

set_option maxHeartbeats 600000 in
theorem translatedTraceBound : TranslatedTraceBoundStatement (E := E) π μ (ρ := ρ) := by
  classical
  intro hρ htc ι a w hsand
  have hthree (u v g : Test) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      ‖operatorTrace (π.action (a i) * (op u * op v) * op g)‖ ≤ B * w i := by
    obtain ⟨C, hC, hnorm⟩ := traceClass_mul_trace_bound (op v) (htc v)
    obtain ⟨D, hD, hS⟩ := hsand g u
    refine ⟨C * D, mul_nonneg hC hD, fun i => ?_⟩
    have hcyc := operatorTraceCyclicity π.Space π.Space (op v) (π.action (a i) * op u) (op g) (htc v)
    have heq : operatorTrace (π.action (a i) * (op u * op v) * op g) =
        operatorTrace (op v * (op g * π.action (a i) * op u)) := by
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hcyc.2.2
    rw [heq, mul_assoc C D]
    exact (hnorm _).trans (mul_le_mul_of_nonneg_left (hS i) hC)
  have htwo (g₁ g₂ : Test) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      ‖operatorTrace (π.action (a i) * (op g₁ * op g₂))‖ ≤ B * w i := by
    obtain ⟨n, u, v, h⟩ := exists_integratedAction_product_sum π μ hρ g₁
    choose B hB hb using fun j => hthree (u j) (v j) g₂
    refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), fun i => ?_⟩
    rw [h, Finset.sum_mul, Finset.mul_sum, operatorTrace_sum_of_traceClass, Finset.sum_mul]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simpa only [mul_assoc] using hb j i
    · intro j
      exact isTraceClass_postcomp _ _
        (isTraceClass_precomp _ _ (isTraceClass_precomp _ _ (htc (u j))))
  intro f
  obtain ⟨n, u, v, h⟩ := exists_integratedAction_product_sum π μ hρ f
  choose B hB hb using fun j => htwo (u j) (v j)
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), fun i => ?_⟩
  rw [π.integratedAction_leftTranslate I μ, ← ContinuousLinearMap.mul_def, h, Finset.mul_sum,
    operatorTrace_sum_of_traceClass, Finset.sum_mul]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb j i)
  · intro j
    exact isTraceClass_postcomp _ _ (isTraceClass_precomp _ _ (htc (u j)))

end Langlands.Archimedean
