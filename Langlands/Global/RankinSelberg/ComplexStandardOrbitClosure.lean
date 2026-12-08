import Langlands.Global.RankinSelberg.ComplexLocalIntertwinerEvaluation
import Langlands.Representation.Archimedean.SmoothCasselmanWallachStatement
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Group invariance of closed standard-module images -/

noncomputable section

open Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal

open Langlands.Archimedean Langlands.Archimedean.ComplexLocalCasimir
open Langlands.LocalFactor.Archimedean DerivativeSmoothVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe uE

variable {n : ℕ} {ds : List ComplexCharacterData}
local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "I" n:max => matrixModel ℂ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (R : G n →* (E →L[ℂ] E))

private theorem rightDerivative_scalarOrbit (ℓ : E →L[ℂ] ℂ)
    (w : D n R) (X : M n) (g : G n) :
    rightDerivative (I n) X (fun a => ℓ (R a (ε n R w))) g =
      ℓ (R g (ε n R (operator (I n) R X w))) := by
  let L := (ℓ.comp (R g)).restrictScalars ℝ
  have hw : ContMDiff (I n) 𝓘(ℝ, E) ∞ (orbitMap R (ε n R w)) := (toSmooth (I n) R w).prop
  have he : (fun a => ℓ (R (g * a) (ε n R w))) = L ∘ orbitMap R (ε n R w) := by
    funext a
    simp only [map_mul]
    rfl
  rw [rightDerivative, he, mfderiv_comp 1 L.differentiableAt.mdifferentiableAt
    (hw.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
  have hoperator : ε n R (operator (I n) R X w) = lieDerivative (I n) R X (ε n R w) := by
    rw [derivativeCLM_apply, derivativeCLM_apply, iteratedLieDerivative_nil,
      iteratedLieDerivative_nil, toSmooth_operator, smoothLieDerivative_apply]
  rw [hoperator]
  rfl

/-- The norm closure of the underlying range in a Banach carrier. -/
def complexStandardUnderlyingRange (p : V n ds →ₗ[ℂ] D n R) : Submodule ℂ E :=
  ((ε n R).toLinearMap.comp p).range.topologicalClosure

/-- The norm closure of the underlying image of a Lie-intertwining map from the
compact-finite complex standard module is invariant under the entire group. -/
theorem complexStandard_rangeClosure_invariant
    (p : V n ds →ₗ[ℂ] D n R)
    (hp : ∀ (X : M n) (v : V n ds),
      p (complexStandardLie n ds (1 ⊗ₜ[ℝ] X) v) = operator (I n) R X (p v))
    (g : G n) {z : E} (hz : z ∈ complexStandardUnderlyingRange R p) :
    R g z ∈ complexStandardUnderlyingRange R p := by
  let P := (ε n R).toLinearMap.comp p
  let C := complexStandardUnderlyingRange R p
  let hclosed : IsClosed (C : Set E) := Submodule.isClosed_topologicalClosure _
  have htranslate (v : V n ds) : R g (P v) ∈ C := by
    by_contra hv
    have hq : C.mkQL (R g (P v)) ≠ 0 :=
      fun h => hv ((Submodule.Quotient.mk_eq_zero C).mp h)
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hq)
    let L := ℓ.comp C.mkQL
    let A : V n ds →ₗ[ℂ] (G n → ℂ) :=
      LinearMap.pi fun a => ((L.comp (R a)).comp (ε n R)).toLinearMap.comp p
    let B : V n ds →ₗ[ℂ] (G n → ℂ) := 0
    let Dreal (X : M n) (w : V n ds) :=
      envelopingAction (complexStandardLie n ds) (realGenerator n X) w
    have hDreal (X : M n) (w : V n ds) :
        Dreal X w = complexStandardLie n ds (1 ⊗ₜ[ℝ] X) w := by
      change envelopingAction (complexStandardLie n ds)
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) w = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    have hA (w : V n ds) : ContMDiff (I n) 𝓘(ℝ, ℂ) ∞ (A w) :=
      (L.restrictScalars ℝ).contDiff.contMDiff.comp (toSmooth (I n) R (p w)).prop
    have hB (w : V n ds) : ContMDiff (I n) 𝓘(ℝ, ℂ) ∞ (B w) := contMDiff_const
    have hDA (X : M n) (w : V n ds) : A (Dreal X w) = rightDerivative (I n) X (A w) := by
      rw [hDreal]
      funext a
      change L (R a (ε n R (p (complexStandardLie n ds (1 ⊗ₜ[ℝ] X) w)))) =
        rightDerivative (I n) X (fun b => L (R b (ε n R (p w)))) a
      rw [hp, rightDerivative_scalarOrbit]
    have hDB (X : M n) (w : V n ds) : B (Dreal X w) = rightDerivative (I n) X (B w) := by
      funext a
      change (0 : ℂ) = rightDerivative (I n) X (fun _ => 0) a
      simp [rightDerivative, mfderiv_const]
    have h₁ (w : V n ds) : A w 1 = B w 1 := by
      change L (R 1 (P w)) = 0
      rw [map_one, one_apply_eq_self]
      change ℓ (C.mkQL (P w)) = 0
      have hqzero : C.mkQL (P w) = 0 :=
        (Submodule.Quotient.mk_eq_zero C).mpr (Submodule.le_topologicalClosure P.range ⟨w, rfl⟩)
      rw [hqzero, map_zero]
    have hEq := eq_of_eval_one_of_analytic_rightDerivative Dreal hA hB
      (analyticOnNhd_unitsExtension_of_standardLie_intertwining A hA hDA)
      (analyticOnNhd_unitsExtension_of_standardLie_intertwining B hB hDB)
      hDA hDB h₁
    have hzero := congrFun (congrFun hEq v) g
    change ℓ (C.mkQL (R g (P v))) = 0 at hzero
    exact norm_ne_zero_iff.mpr hq (Complex.ofReal_eq_zero.mp (hℓ.symm.trans hzero))
  change z ∈ closure (P.range : Set E) at hz
  have himage : R g z ∈ closure (R g '' (P.range : Set E)) :=
    mem_closure_image (R g).continuous.continuousAt hz
  exact closure_minimal (by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact htranslate v) hclosed himage

end Langlands.Global.RankinSelbergGlobal
