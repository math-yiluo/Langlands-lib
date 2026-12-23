import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCasimirRecurrence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviEvaluation

/-! # The Levi Casimir acting on smooth moments -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module MeasureTheory _root_.Polynomial

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

section Hom

variable (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)
  {E : Type*} [AddCommGroup E] [Module ℂ E] (d : R.lieAlgebra → End ℂ E)

/-- Infinitesimal action on linear maps to smooth vectors, for a given
infinitesimal action on the source. -/
def smoothHomDerivative (X : R.lieAlgebra) : End ℂ (E →ₗ[ℂ] HilbertSmooth R π) where
  toFun L := (HilbertSmooth.operator R π X).comp L - L.comp (d X)
  map_add' L M := by
    apply LinearMap.ext
    intro e
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    abel
  map_smul' c L := by
    apply LinearMap.ext
    intro e
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
      RingHom.id_apply, smul_sub]

/-- Quadratic trace contraction for the action on linear maps. -/
def smoothHomCasimir : End ℂ (E →ₗ[ℂ] HilbertSmooth R π) :=
  ∑ i, smoothHomDerivative R π d (R.regularTraceBasis i) *
    smoothHomDerivative R π d (R.regularTraceDual i)

end Hom

namespace WeylLift

variable {P Q : ParabolicPair R} (w : WeylLift P Q) {j : ℕ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ) (ν : P.ComplexDual)

local notation "I" => P.normalizedInductionSmooth σ
local notation "E" => P.nilradicalCoeffSpace j
local notation "δ" => P.determinantShift j
local notation "τ" => w.act σ
local notation "U" => HilbertSmooth Q.zeroLevi (τ)
local notation "m" => Q.zeroLeviLieMap zeroLeviLieAlgebra
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R
local notation "J" => w.integralFamily hσ hμ ν
local notation "ev" => leviEval (σ := τ) (fun g => hσ (w.levi g)) (w.parameter ν)

/-- Derivative on the nilradical coefficient space restricted to the target zero Levi. -/
def momentLeviDerivative (P Q : ParabolicPair R) (j : ℕ) :
    Q.zeroLevi.lieAlgebra → End ℂ (P.nilradicalCoeffSpace j) :=
  fun X => (P.isTranslationSpace_nilradicalCoeffSpace j).leftDerivative R
    (Q.zeroLeviLieMap zeroLeviLieAlgebra X)

/-- Lift the moments of a section simultaneously to the smooth vectors of
the transported inducing representation. -/
def smoothMoment (j : ℕ) : I (ν + P.determinantShift j) →ₗ[ℂ]
    (P.nilradicalCoeffSpace j →ₗ[ℂ] U) where
  toFun F :=
    { toFun := fun e => ev (J (momentMul σ ν e F))
      map_add' := by
        intro e f
        have h : momentMul σ ν (e + f) F = momentMul σ ν e F + momentMul σ ν f F :=
          Subtype.ext (funext fun _ => add_smul _ _ _)
        rw [h, map_add, map_add]
      map_smul' := by
        intro c e
        have h : momentMul σ ν (c • e) F = c • momentMul σ ν e F :=
          Subtype.ext (funext fun _ => mul_smul _ _ _)
        rw [h, map_smul, map_smul, RingHom.id_apply] }
  map_add' F F' := by
    apply LinearMap.ext
    intro e
    change ev (J (momentMul σ ν e (F + F'))) = ev (J (momentMul σ ν e F)) +
      ev (J (momentMul σ ν e F'))
    rw [map_add, map_add, map_add]
  map_smul' c F := by
    apply LinearMap.ext
    intro e
    change ev (J (momentMul σ ν e (c • F))) = c • ev (J (momentMul σ ν e F))
    rw [map_smul, map_smul, map_smul]

local notation "L" => w.smoothMoment hσ hμ ν j
local notation "dₘ" => momentLeviDerivative P Q j

theorem smoothMoment_val (F : I (ν + δ)) (e : E) :
    HilbertSmooth.derivative Q.zeroLevi (τ) [] (L F e) = w.integralMoment hσ hμ e ν F :=
  leviEval_val (σ := τ) (fun g => hσ (w.levi g)) (w.parameter ν) _

theorem smoothMoment_derivative (X : Q.zeroLevi.lieAlgebra) (F : I (ν + δ)) :
    L (indDerivative σ (ν + δ) (m X) F) = smoothHomDerivative Q.zeroLevi (τ) dₘ X (L F) := by
  apply LinearMap.ext
  intro e
  change ev (J (momentMul σ ν e (indDerivative σ (ν + δ) (m X) F))) =
    HilbertSmooth.operator Q.zeroLevi (τ) X (ev (J (momentMul σ ν e F))) -
      ev (J (momentMul σ ν (d (m X) e) F))
  rw [← leviEval_derivative (P := Q) (σ := τ) (fun g => hσ (w.levi g)) (w.parameter ν) X,
    ← map_indDerivative σ ν (τ) (w.parameter ν) hσ
    (fun g => hσ (w.levi g)) (J) (w.continuous_integralFamily hσ hμ ν),
    indDerivative_momentMul, map_add, map_add]
  abel

theorem smoothMoment_leviCasimir (F : I (ν + δ)) :
    L (indLeviCasimir hσ (ν + δ) Q F) = smoothHomCasimir Q.zeroLevi (τ) dₘ (L F) := by
  simp only [indLeviCasimir_eq_sum, smoothHomCasimir, LinearMap.sum_apply, End.mul_apply,
    map_sum, smoothMoment_derivative]

theorem integralMoment_aeval_eq_zero (q : ℂ[X])
    (hq : aeval (smoothHomCasimir Q.zeroLevi (τ) dₘ) q = 0) (e : E) (F : I (ν + δ)) :
    w.integralMoment hσ hμ e ν (aeval (indLeviCasimir hσ (ν + δ) Q) q F) = 0 := by
  have h := map_aeval_apply_of_intertwines (L) (indLeviCasimir hσ (ν + δ) Q)
    (smoothHomCasimir Q.zeroLevi (τ) dₘ) (w.smoothMoment_leviCasimir hσ hμ ν) q F
  rw [← w.smoothMoment_val hσ hμ, h, hq, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

variable [IsFiniteMeasureOnCompacts μ] (hw : w.HasOppositeRepresentatives)

/-- The two polynomial inputs now concern only smooth inducing vectors and
their finite dimensional twists, independently of the split parameter. -/
def continuationOfSmoothCasimirs
    (hp : ∃ p : ℂ[X], p.Monic ∧ aeval (smoothTraceCasimir P.zeroLevi σ) p = 0)
    (hq : ∀ j : ℕ, ∃ q : ℂ[X], q.Monic ∧
      aeval (smoothHomCasimir Q.zeroLevi (τ) (momentLeviDerivative P Q j)) q = 0) :
    w.Continuation σ μ :=
  w.continuationOfCasimirAnnihilators hσ hμ hw (by
    obtain ⟨p, hpm, hp⟩ := hp
    exact ⟨p, hpm, fun x => aeval_indCentral_eq_zero hσ x p hp⟩) fun j e => by
      obtain ⟨q, hqm, hq⟩ := hq j
      exact ⟨q, hqm, fun ν => w.integralMoment_aeval_eq_zero hσ hμ ν q hq e⟩

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
