import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentDerivative
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluationShift

/-! # Determinant coefficients with meromorphic moments -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic Module MeasureTheory

universe u v b a

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

local notation "I" => P.normalizedInductionSmooth σ

section Families

variable {U₀ U : Set P.ComplexDual} {V : Type a} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {p : P.ComplexDual → P.ComplexDual} {hσ : σ.IsUnitary}

/-- Right composition with an infinitesimal translation, on families of evaluations. -/
def evalDerivative (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (p : P.ComplexDual → P.ComplexDual) (V : Type a) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (X : R.lieAlgebra) :
    End ℂ (∀ t, P.normalizedInductionSmooth σ (p t) →ₗ[ℂ] V) where
  toFun L t := (L t).comp (indDerivative σ (p t) X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalDerivative_commute (X : R.lieAlgebra) (f : P.ComplexDual → ℂ) :
    Commute (evalDerivative σ p V X) (familyMul _ f) := rfl

theorem evalDerivative_mem (hp : Differentiable ℂ p) (X : R.lieAlgebra)
    {L : ∀ t, I (p t) →ₗ[ℂ] V} (hL : L ∈ meromorphicEvaluations hσ p U₀ U V) :
    evalDerivative σ p V X L ∈ meromorphicEvaluations hσ p U₀ U V :=
  (entireStable_extendibleEvaluations hσ p U₀ U V).map_saturation
    (fun _ h => derivative_mem_extendibleEvaluations hσ hp X h)
    (evalDerivative_commute X) _ hL

theorem entire_mul_mem {f : P.ComplexDual → ℂ} (hf : Differentiable ℂ f)
    {L : ∀ t, I (p t) →ₗ[ℂ] V} (hL : L ∈ meromorphicEvaluations hσ p U₀ U V) :
    (fun t => f t • L t) ∈ meromorphicEvaluations hσ p U₀ U V :=
  (entireStable_extendibleEvaluations hσ p U₀ U V).stable_saturation f hf _ hL

end Families

namespace WeylLift

variable (w : WeylLift P Q) [MeasurableSpace w.domain] {μ : Measure w.domain}
  [BorelSpace w.domain] (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ) {j : ℕ}

local notation "δ" => P.determinantShift j
local notation "E" => P.nilradicalCoeffSpace j
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R

def momentMap (j : ℕ) : P.nilradicalCoeffSpace j →ₗ[ℂ]
    (∀ ν, I (ν + P.determinantShift j) →ₗ[ℂ] σ.Space) where
  toFun := w.integralMoment hσ hμ
  map_add' e f := by
    funext ν
    apply LinearMap.ext
    intro F
    have he : momentMul σ ν (e + f) F = momentMul σ ν e F + momentMul σ ν f F :=
      Subtype.ext (funext fun _ => add_smul _ _ _)
    simp only [integralMoment, LinearMap.comp_apply, he, map_add, Pi.add_apply, LinearMap.add_apply]
  map_smul' c e := by
    funext ν
    apply LinearMap.ext
    intro F
    have he : momentMul σ ν (c • e) F = c • momentMul σ ν e F :=
      Subtype.ext (funext fun _ => mul_smul _ _ _)
    simp only [integralMoment, LinearMap.comp_apply, he, map_smul, RingHom.id_apply,
      Pi.smul_apply, LinearMap.smul_apply]

abbrev momentTarget (j : ℕ) :=
  meromorphicEvaluations hσ (· + P.determinantShift j) (w.shiftedRegion μ 0)
    (w.shiftedRegion μ j) σ.Space

/-- Coefficients for which the shifted moment admits a regular extension after
multiplication by one nonzero entire scalar function. -/
def meromorphicCoeffs (j : ℕ) : Submodule ℂ (P.nilradicalCoeffSpace j) :=
  (w.momentTarget (μ := μ) hσ j).comap (w.momentMap hσ hμ j)

theorem mem_meromorphicCoeffs {e : E} :
    e ∈ w.meromorphicCoeffs hσ hμ j ↔
      w.integralMoment hσ hμ e ∈ w.momentTarget (μ := μ) hσ j := Iff.rfl

theorem split_mem_meromorphicCoeffs {e : E} (he : e ∈ w.meromorphicCoeffs hσ hμ j)
    (X : Q.splitPart) : d (Q.splitLieMap X) e ∈ w.meromorphicCoeffs hσ hμ j := by
  rw [mem_meromorphicCoeffs] at he ⊢
  have hd : Differentiable ℂ (fun ν => w.parameter ν X + (Q.rho X : ℂ)) :=
    ((Q.complexDualEvalCLM X).differentiable.comp w.parameterEquiv.differentiable).add_const _
  rw [show w.integralMoment hσ hμ (d (Q.splitLieMap X) e) =
      (fun ν => (w.parameter ν X + (Q.rho X : ℂ)) • w.integralMoment hσ hμ e ν) -
        evalDerivative σ (· + δ) σ.Space (Q.splitLieMap X) (w.integralMoment hσ hμ e)
      from funext (w.integralMoment_split hσ hμ e X)]
  exact Submodule.sub_mem _ (entire_mul_mem hd he)
    (evalDerivative_mem (differentiable_id.add_const δ) _ he)

theorem nil_mem_meromorphicCoeffs {e : E} (he : e ∈ w.meromorphicCoeffs hσ hμ j)
    {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ Q.nilradical) :
    d X e ∈ w.meromorphicCoeffs hσ hμ j := by
  rw [mem_meromorphicCoeffs] at he ⊢
  rw [show w.integralMoment hσ hμ (d X e) =
      -(evalDerivative σ (· + δ) σ.Space X (w.integralMoment hσ hμ e))
      from funext (w.integralMoment_nil hσ hμ e hX)]
  exact Submodule.neg_mem _ (evalDerivative_mem (differentiable_id.add_const δ) _ he)

theorem constant_mem_meromorphicCoeffs [IsFiniteMeasureOnCompacts μ]
    (hw : w.HasOppositeRepresentatives) {e : E}
    (he : ∀ n : radical Q, e.val ((n : G)⁻¹ * w.rep) = e.val w.rep) :
    e ∈ w.meromorphicCoeffs hσ hμ j :=
  (entireStable_extendibleEvaluations hσ (· + δ) (w.shiftedRegion μ 0)
    (w.shiftedRegion μ j) σ.Space).le_saturation
    (w.extendible_integralMoment_of_constant hσ hμ hw he)

theorem moment_split_mod {e : E} (X : Q.splitPart) (c : ℂ)
    (he : d (Q.splitLieMap X) e - c • e ∈ w.meromorphicCoeffs hσ hμ j) :
    evalDerivative σ (· + δ) σ.Space (Q.splitLieMap X) (w.integralMoment hσ hμ e) -
      (fun ν => (w.parameter ν X + (Q.rho X : ℂ) - c) • w.integralMoment hσ hμ e ν) ∈
        w.momentTarget (μ := μ) hσ j := by
  have he' : w.momentMap hσ hμ j (d (Q.splitLieMap X) e - c • e) ∈
      w.momentTarget (μ := μ) hσ j := he
  rw [map_sub, map_smul] at he'
  convert (w.momentTarget (μ := μ) hσ j).neg_mem he' using 1
  funext ν
  change (w.integralMoment hσ hμ e ν).comp (indDerivative σ (ν + δ) (Q.splitLieMap X)) -
    (w.parameter ν X + (Q.rho X : ℂ) - c) • w.integralMoment hσ hμ e ν =
      -(w.integralMoment hσ hμ (d (Q.splitLieMap X) e) ν - c • w.integralMoment hσ hμ e ν)
  rw [integralMoment_split, sub_smul]
  abel

theorem moment_nil_mod {e : E} {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ Q.nilradical)
    (he : d X e ∈ w.meromorphicCoeffs hσ hμ j) :
    evalDerivative σ (· + δ) σ.Space X (w.integralMoment hσ hμ e) ∈
        w.momentTarget (μ := μ) hσ j := by
  rw [mem_meromorphicCoeffs] at he
  rw [show w.integralMoment hσ hμ (d X e) =
      -(evalDerivative σ (· + δ) σ.Space X (w.integralMoment hσ hμ e))
      from funext (w.integralMoment_nil hσ hμ e hX)] at he
  exact (Submodule.neg_mem_iff _).mp he

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
