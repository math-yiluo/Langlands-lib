import Langlands.Shimura.Unitary.HarrisBallOriginEvaluation
import Langlands.Shimura.Unitary.HarrisBallUniformPolynomialLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Point evaluation on the weighted Harris ball -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [FiniteDimensional ℂ F]

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r
local notation "L²" => Lp F 2 (ballMeasure r)

variable (W : BallSectionWeight r F) (τ : BallLeviAction r F)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "P" => ballPolynomialSpace W

/-- Evaluation in the invariant trivialization is origin evaluation after reflection. -/
def ballEvaluateAt (z : HarrisNegativeBall r) : L² →L[ℂ] F :=
  (ballEvaluateOrigin W τ hW).comp
    (ballInducedOperator τ.stabilizerAction (ballReflection_preserves z.property)).toContinuousLinearMap

/-- The point evaluations extended by zero off the open ball. -/
def ballPointValues (φ : L²) (z : V) : F := by
  classical
  exact if hz : z ∈ B then ballEvaluateAt W τ hW ⟨z, hz⟩ φ else 0

variable [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer) (hτ : τ.IsRegular)

include hirr hτ in
/-- The bounded origin evaluation of a translate is given by the Levi factor at the
inverse image of the origin. -/
theorem ballEvaluateOrigin_induced_polynomial {a : A} (ha : star a * J * a = J)
    (p : MvPolynomial (Fin r) ℂ) (v : F) :
    ballEvaluateOrigin W τ hW
        (ballInducedOperator τ.stabilizerAction ha (ballWeightedToLp W (ballPolynomialVector p v))) =
      τ.toFun (ballLeviFactor a (harrisBallCoordinates (a⁻¹, 0)))
        (ballPolynomialVector p v (ballClosedCoordinates (inv_preserves ha) (ballClosedOrigin r))) := by
  obtain ⟨f, hf, heq, hformula⟩ :=
    exists_ballInducedOperator_uniformPolynomialLimit τ W hτ hW ha p v
  rw [heq, ballEvaluateOrigin_weightedToLp W τ hW hirr hf]
  exact hformula (ballClosedOrigin r) (harrisBallOrigin r).property

include hirr hτ in
theorem ballEvaluateAt_polynomial (z : HarrisNegativeBall r) (p : MvPolynomial (Fin r) ℂ)
    (v : F) :
    ballEvaluateAt W τ hW z (ballWeightedToLp W (ballPolynomialVector p v)) =
      W.toFun z.val (ballPolynomialVector p v ⟨z.val, harrisNegativeBallSet_subset_closedBall z.2⟩) := by
  have hz := (mem_harrisNegativeBallSet_iff _).1 z.property
  have hinv : (ballReflection z.val)⁻¹ = ballReflection z.val :=
    Matrix.inv_eq_left_inv (ballReflection_mul_self hz)
  have hy : ballClosedCoordinates (inv_preserves (ballReflection_preserves z.property))
      (ballClosedOrigin r) = ⟨z.val, harrisNegativeBallSet_subset_closedBall z.property⟩ := by
    apply Subtype.ext
    change harrisBallCoordinates ((ballReflection z.val)⁻¹, 0) = z.val
    rw [hinv, harrisBallCoordinates_ballReflection_zero hz]
  change ballEvaluateOrigin W τ hW
    (ballInducedOperator τ.stabilizerAction (ballReflection_preserves z.property)
      (ballWeightedToLp W (ballPolynomialVector p v))) = _
  rw [ballEvaluateOrigin_induced_polynomial W τ hW hirr hτ, hy,
    hinv, harrisBallCoordinates_ballReflection_zero hz, hW]
  rfl

include hirr hτ in
theorem ballEvaluateAt_weightedToLp (z : HarrisNegativeBall r) {f : C(D, F)}
    (hf : f ∈ (ballPolynomials r F).topologicalClosure) :
    ballEvaluateAt W τ hW z (ballWeightedToLp W f) =
      W.toFun z.val (f ⟨z.val, harrisNegativeBallSet_subset_closedBall z.property⟩) := by
  let z' : D := ⟨z.val, harrisNegativeBallSet_subset_closedBall z.property⟩
  let l := (ballEvaluateAt W τ hW z).comp (ballWeightedToLp W)
  let m := (W.toFun z.val).comp (ContinuousMap.evalCLM ℂ z' (M := F))
  have hle : ballPolynomials r F ≤ l.toLinearMap.eqLocus m.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, v⟩, rfl⟩
    exact ballEvaluateAt_polynomial W τ hW hirr hτ z p v
  exact Submodule.topologicalClosure_minimal _ hle (isClosed_eq l.continuous m.continuous) hf

include hirr hτ in
/-- Point evaluation of a vector in the weighted polynomial closure recovers its
invariant \(L^2\) representative almost everywhere. -/
theorem ballPointValues_ae_eq {φ : L²} (hφ : φ ∈ P) :
    ballPointValues W τ hW φ =ᵐ[ballMeasure r] φ := by
  let S := (ballPolynomials r F).map (ballWeightedToLp W).toLinearMap
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (show φ ∈ closure (S : Set L²) from hφ)
  have hex (n : ℕ) : ∃ f ∈ ballPolynomials r F, ballWeightedToLp W f = s n := hs n
  choose f hf hfs using hex
  have hall (n : ℕ) : s n =ᵐ[ballMeasure r] ballWeightedFunction W (f n) :=
    hfs n ▸ coeFn_ballWeightedToLp W (f n)
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_mem_harrisNegativeBallSet, ae_all_iff.mpr hall, hkae] with z hz hsfun hpoint
  let e := ballEvaluateAt W τ hW (⟨z, hz⟩ : HarrisNegativeBall r)
  have hcont : Tendsto (fun n => e (s (k n))) atTop (𝓝 (e φ)) :=
    (e.continuous.continuousAt.tendsto.comp hlim).comp hk.tendsto_atTop
  have heq (n : ℕ) : e (s (k n)) = s (k n) z := by
    rw [hsfun (k n), ← hfs (k n),
      ballWeightedFunction_apply_of_mem W _ (harrisNegativeBallSet_subset_closedBall hz)]
    exact ballEvaluateAt_weightedToLp W τ hW hirr hτ ⟨z, hz⟩
      (Submodule.le_topologicalClosure _ (hf (k n)))
  simp only [ballPointValues, dite_eq_left hz]
  exact tendsto_nhds_unique (by simpa only [heq] using hcont) hpoint

private theorem ballLeviTrivialization_origin_mem :
    ballLeviTrivialization (0 : V) ∈ ballStabilizerSet r := by
  have hzero : (0 : V) ∈ B := (harrisBallOrigin r).property
  have hmem : ballReflection (0 : V) ∈ ballStabilizerSet r :=
    ⟨ballReflection_preserves hzero, harrisBallCoordinates_ballReflection_zero
      ((mem_harrisNegativeBallSet_iff _).mp hzero)⟩
  rw [ballLeviTrivialization, ballLeviFactor_zero_of_commute
    (ballStabilizerSet_subset_complexLeviSet hmem).2]
  exact hmem

include hirr hτ in
/-- The norms of the translated origin evaluation and the invariant point evaluation
at the inverse image of the origin agree. -/
theorem norm_ballEvaluateOrigin_induced {a : A} (ha : star a * J * a = J)
    {φ : L²} (hφ : φ ∈ P) :
    ‖ballEvaluateOrigin W τ hW (ballInducedOperator τ.stabilizerAction ha φ)‖ =
      ‖ballPointValues W τ hW φ (harrisBallCoordinates (a⁻¹, 0))‖ := by
  have hzero : (0 : V) ∈ B := (harrisBallOrigin r).property
  have hy := harrisBallCoordinates_mem (inv_preserves ha) hzero
  let y : HarrisNegativeBall r := ⟨harrisBallCoordinates (a⁻¹, 0), hy⟩
  let l := (W.toFun (0 : V)).comp ((ballEvaluateOrigin W τ hW).comp
    (ballInducedOperator τ.stabilizerAction ha).toContinuousLinearMap)
  let m := (τ.toFun (ballCocycle a 0)).comp (ballEvaluateAt W τ hW y)
  let L := ballWeightedToLp W
  have hspan : ballPolynomials r F ≤ (l.comp L).toLinearMap.eqLocus (m.comp L).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, v⟩, rfl⟩
    change W.toFun (0 : V) (ballEvaluateOrigin W τ hW
      (ballInducedOperator τ.stabilizerAction ha (L (ballPolynomialVector p v)))) =
        τ.toFun (ballCocycle a 0) (ballEvaluateAt W τ hW y (L (ballPolynomialVector p v)))
    rw [ballEvaluateOrigin_induced_polynomial W τ hW hirr hτ,
      ballEvaluateAt_polynomial W τ hW hirr hτ, hW (0 : V), hW y.val]
    exact (DFunLike.congr_fun (τ.trivialization_equivariance ha hzero)
      (ballPolynomialVector p v (ballClosedCoordinates (inv_preserves ha) (ballClosedOrigin r)))).symm
  have hmap : (ballPolynomials r F).map L.toLinearMap ≤ l.toLinearMap.eqLocus m.toLinearMap := by
    rintro _ ⟨f, hf, rfl⟩
    exact hspan hf
  have heq : l φ = m φ :=
    Submodule.topologicalClosure_minimal _ hmap (isClosed_eq l.continuous m.continuous) hφ
  have hn := congrArg norm heq
  change ‖W.toFun (0 : V) (ballEvaluateOrigin W τ hW (ballInducedOperator τ.stabilizerAction ha φ))‖ =
    ‖τ.toFun (ballCocycle a 0) (ballEvaluateAt W τ hW y φ)‖ at hn
  rw [hW, τ.norm_map ballLeviTrivialization_origin_mem, τ.norm_map (ballCocycle_mem ha hzero)] at hn
  simpa only [ballPointValues, dite_eq_left hy] using hn

end Langlands.Shimura
