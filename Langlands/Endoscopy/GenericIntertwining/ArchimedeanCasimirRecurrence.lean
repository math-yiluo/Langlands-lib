import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluationCasimir
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHighestMoment

/-! # Highest moments and the Casimir recurrence -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Analysis.Meromorphic Module MeasureTheory _root_.Polynomial

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q) {j : ℕ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)

local notation "I" => P.normalizedInductionSmooth σ
local notation "E" => P.nilradicalCoeffSpace j
local notation "δ" => P.determinantShift j
local notation "D" => evalDerivative σ (· + δ) σ.Space
local notation "A" => evalCentral hσ (· + δ) σ.Space
local notation "B" => evalLeviCasimir hσ (· + δ) σ.Space Q
local notation "M" => w.momentTarget (μ := μ) hσ j
local notation "a" => Q.splitLieMap
local notation "H" => Q.splitCasimirBasis
local notation "H'" => Q.splitCasimirDual
local notation "N" => Q.nilCasimirVector
local notation "O" => Q.oppCasimirVector
local notation "b₀" => w.integralMoment hσ hμ

private def splitRemainder (c : Q.ComplexDual) (X Y : Q.splitPart)
    (L : ∀ ν, I (ν + δ) →ₗ[ℂ] σ.Space) :=
  D (a Y) (D (a X) L) - (2 * (Q.rho X : ℂ)) • D (a Y) L -
    (fun ν => (((w.parameter ν - c) X - (Q.rho X : ℂ)) *
      ((w.parameter ν - c) Y + (Q.rho Y : ℂ))) • L ν)

private theorem splitRemainder_mem {e : E} {c : Q.ComplexDual}
    (he : w.IsHighestMoment hσ hμ e c) (X Y : Q.splitPart) :
    w.splitRemainder (σ := σ) (j := j) c X Y (b₀ e) ∈ M := by
  have hf : Differentiable ℂ (fun ν => w.parameter ν X - c X - (Q.rho X : ℂ)) :=
    (((Q.complexDualEvalCLM X).differentiable.comp w.parameterEquiv.differentiable).sub_const
      (c X)).sub_const _
  have hp : Differentiable ℂ (fun ν => ν + δ) := differentiable_id.add_const δ
  have h₁ := evalDerivative_mem hp (a Y)
    (w.moment_split_mod hσ hμ X (c X) (he.1 X))
  have h₂ := entire_mul_mem hf (w.moment_split_mod hσ hμ Y (c Y) (he.1 Y))
  convert (M).add_mem h₁ h₂ using 1
  funext ν
  apply LinearMap.ext
  intro F
  simp only [splitRemainder, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.add_apply, evalDerivative_apply]
  have hsub (Z : Q.splitPart) : (w.parameter ν - c) Z = w.parameter ν Z - c Z := rfl
  rw [hsub, hsub]
  module

set_option maxHeartbeats 500000 in
omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
private theorem casimir_difference (c : Q.ComplexDual) (L : ∀ ν, I (ν + δ) →ₗ[ℂ] σ.Space) :
    A L - B L - familyMul _ (w.splitScalarDifference δ c) L =
      (∑ i, w.splitRemainder (σ := σ) (j := j) c (H i) (H' i) L) +
      ∑ i, (D (O i) (D (N i) L) + D (O i) (D (N i) L)) := by
  funext ν
  apply LinearMap.ext
  intro F
  change L ν (indCentral hσ (ν + δ) F) - L ν (indLeviCasimir hσ (ν + δ) Q F) -
    w.splitScalarDifference δ c ν • L ν F = _
  rw [indCentral, indCasimir_decomposition hσ (ν + δ) Q, splitScalarDifference]
  simp only [ParabolicPair.splitCasimirScalar, splitRemainder, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, Finset.sum_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    End.mul_apply, End.one_apply, map_add, map_sub, map_smul, map_sum, evalDerivative_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_smul, Finset.sum_smul]
  abel

/-- The two Casimirs differ on a highest moment by the split scalar difference
modulo moments already admitting meromorphic continuation. -/
theorem casimir_difference_mem {e : E} {c : Q.ComplexDual} (he : w.IsHighestMoment hσ hμ e c) :
    A (b₀ e) - B (b₀ e) - familyMul _ (w.splitScalarDifference δ c) (b₀ e) ∈ M := by
  rw [w.casimir_difference hσ (j := j)]
  refine (M).add_mem ((M).sum_mem fun i _ => w.splitRemainder_mem hσ hμ he _ _)
    ((M).sum_mem fun i _ => ?_)
  have hn := Q.nilCasimirVector_mem i
  have h := evalDerivative_mem (differentiable_id.add_const δ) (O i)
    (w.moment_nil_mod hσ hμ hn (he.2.1 (N i) hn))
  exact (M).add_mem h h

theorem mem_meromorphicCoeffs_of_casimirs {e : E} {c : Q.ComplexDual}
    (he : w.IsHighestMoment hσ hμ e c) {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (hA : aeval A p (b₀ e) = 0) (hB : aeval B q (b₀ e) = 0) :
    e ∈ w.meromorphicCoeffs hσ hμ j := by
  rw [mem_meromorphicCoeffs]
  have hs := entireStable_extendibleEvaluations hσ (· + δ) (w.shiftedRegion μ 0)
    (w.shiftedRegion μ j) σ.Space
  exact hs.mem_saturation_of_difference («A» := A) («B» := B)
    (evalCentral_mem hσ (differentiable_id.add_const δ))
    (evalLeviCasimir_mem hσ Q (differentiable_id.add_const δ))
    (evalCentral_commute_levi hσ _ _ Q) (fun _ => rfl) (fun _ => rfl)
    (w.differentiable_splitScalarDifference δ c)
    (w.splitScalarDifference_nonconstant he.2.2) hp hq hA hB (w.casimir_difference_mem hσ hμ he)

variable [IsFiniteMeasureOnCompacts μ] (hw : w.HasOppositeRepresentatives)

/-- Continuation from a fixed monic relation on the induced representations
and a monic Levi relation for each shifted moment, uniform in the parameter. -/
def continuationOfCasimirAnnihilators
    (hp : ∃ p : ℂ[X], p.Monic ∧ ∀ x : P.ComplexDual, aeval (indCentral hσ x) p = 0)
    (hq : ∀ (j : ℕ) (e : P.nilradicalCoeffSpace j), ∃ q : ℂ[X], q.Monic ∧
      ∀ (ν : P.ComplexDual) (F : I (ν + P.determinantShift j)),
        b₀ e ν (aeval (indLeviCasimir hσ (ν + P.determinantShift j) Q) q F) = 0) :
    w.Continuation σ μ :=
  w.continuationOfHighestMoments hσ hμ hw fun i e c he => by
    obtain ⟨p, hpm, hp⟩ := hp
    obtain ⟨q, hqm, hq⟩ := hq (i + 1) e
    refine w.mem_meromorphicCoeffs_of_casimirs hσ hμ he hpm hqm ?_ ?_
    · funext ν
      apply LinearMap.ext
      intro F
      rw [evalCentral, aeval_familyPrecomp, hp, LinearMap.zero_apply, map_zero]
      rfl
    · funext ν
      apply LinearMap.ext
      intro F
      rw [evalLeviCasimir, aeval_familyPrecomp]
      exact hq ν F

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
