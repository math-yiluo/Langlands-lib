import Langlands.Galois.Local.SeparableUnramifiedNormedAction
import Langlands.Geometry.Analytic.GroundFieldExtensionSemilinearAction
import Langlands.Global.FiniteCompletionUnramified

/-! # The unramified coefficient action in the varying-field analytic category -/

noncomputable section

open CategoryTheory
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Analytic.PresentedAffinoidAlgebra.GroundFieldExtension
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion

set_option autoImplicit false

namespace Langlands.Global.FiniteCompletion

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)

/-- The finite-place completion with the norm used for the unramified extension. -/
abbrev unramifiedBaseAnalyticField : CompleteUltrametricField :=
  @CompleteUltrametricField.of (FiniteCompletion F v) (unramifiedBaseNormedField v).toNormedField
    (unramifiedBase_ultrametric v) (unramifiedBase_complete v)

/-- The actual completion of the maximal unramified extension as an analytic field. -/
abbrev unramifiedCompletedAnalyticField : CompleteUltrametricField :=
  CompleteUltrametricField.of (CompletedUnramified v)

/-- The isometric field embedding used for the analytic unramified scalar extension. -/
def unramifiedAnalyticFieldInclusion : unramifiedBaseAnalyticField v ⟶
    unramifiedCompletedAnalyticField v :=
  @CompleteUltrametricField.ofNormedAlgebra _ _ (completedUnramifiedNormedAlgebra v)

/-- The embedding induces the original normed algebra of the completed extension. -/
theorem unramifiedAnalyticFieldInclusion_normedAlgebra :
    (unramifiedAnalyticFieldInclusion v).normedAlgebra = completedUnramifiedNormedAlgebra v := by
  have h := Algebra.algebra_ext (unramifiedAnalyticFieldInclusion v).normedAlgebra.toAlgebra
    (completedUnramifiedNormedAlgebra v).toAlgebra (fun _ => rfl)
  generalize (unramifiedAnalyticFieldInclusion v).normedAlgebra = P at h ⊢
  generalize completedUnramifiedNormedAlgebra v = Q at h ⊢
  cases P
  cases Q
  cases h
  rfl

/-- The actual unramified Galois action as isometric automorphisms of the analytic
coefficient extension. -/
def unramifiedIsometricGaloisAction : UnramifiedGaloisGroup v →*
    CoefficientAutomorphisms (unramifiedAnalyticFieldInclusion v) := by
  let σRing (σ : UnramifiedGaloisGroup v) := (completedUnramifiedGaloisAction v σ).toRingEquiv
  have commutes (σ : UnramifiedGaloisGroup v) (x : FiniteCompletion F v) :=
    (completedUnramifiedGaloisAction v σ).commutes x
  letI : NormedField (FiniteCompletion F v) := (unramifiedBaseNormedField v).toNormedField
  letI : NormedAlgebra (FiniteCompletion F v) (CompletedUnramified v) :=
    (unramifiedAnalyticFieldInclusion v).normedAlgebra
  letI : Algebra (FiniteCompletion F v) (CompletedUnramified v) :=
    (unramifiedAnalyticFieldInclusion v).normedAlgebra.toAlgebra
  change UnramifiedGaloisGroup v →*
    isometricAutomorphisms (FiniteCompletion F v) (CompletedUnramified v)
  refine {
    toFun := fun σ => ⟨{
      __ := σRing σ
      commutes' := commutes σ },
      completedUnramifiedGaloisAction_norm v σ⟩
    map_one' := ?_
    map_mul' := ?_ }
  · apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change completedUnramifiedGaloisAction v 1 x = x
    rw [map_one]
    rfl
  · intro σ τ
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change completedUnramifiedGaloisAction v (σ * τ) x =
      completedUnramifiedGaloisAction v σ (completedUnramifiedGaloisAction v τ x)
    rw [map_mul]
    rfl

@[simp]
theorem unramifiedIsometricGaloisAction_apply (σ : UnramifiedGaloisGroup v)
    (x : CompletedUnramified v) :
    coefficientFieldMap (unramifiedIsometricGaloisAction v σ) x =
      completedUnramifiedGaloisAction v σ x := rfl

/-- The actual coefficient orbits are continuous for the Krull topology. -/
theorem unramifiedIsometricGaloisAction_orbitContinuous (x : CompletedUnramified v) :
    Continuous (fun σ : UnramifiedGaloisGroup v =>
      coefficientFieldMap (unramifiedIsometricGaloisAction v σ) x) := by
  let := valuativeRel v
  let := isNonarchimedeanLocalField v
  exact completedFieldAut_orbitContinuous (FiniteCompletion F v) x

/-- The unramified group acts semilinearly on analytic scalar extension. -/
def unramifiedAnalyticScalarAction (X : (unramifiedBaseAnalyticField v).CompatibleAnalyticCategory.{0, 0}) :
    UnramifiedGaloisGroup v →* Aut (scalarExtendedSpace (unramifiedAnalyticFieldInclusion v) X) :=
  (coefficientAnalyticAction (unramifiedAnalyticFieldInclusion v) X).comp
    (unramifiedIsometricGaloisAction v)

/-- On pullbacks, the semilinear action uses the inverse field automorphism. -/
theorem unramifiedAnalyticScalarAction_fieldMap
    (X : (unramifiedBaseAnalyticField v).CompatibleAnalyticCategory.{0, 0})
    (σ : UnramifiedGaloisGroup v) :
    fieldMap ((unramifiedAnalyticScalarAction v X σ).asIso.hom) =
      coefficientFieldMap (unramifiedIsometricGaloisAction v σ⁻¹) := by
  change fieldMap (coefficientLift (unramifiedAnalyticFieldInclusion v) X
    (unramifiedIsometricGaloisAction v σ)) = _
  rw [fieldMap_coefficientLift, map_inv]

end Langlands.Global.FiniteCompletion
