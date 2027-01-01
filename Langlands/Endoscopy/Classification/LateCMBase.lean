import Langlands.Endoscopy.Classification.LateInert
import Langlands.Global.Arithmetic.CMHalfWeightLocalNormControl
import Langlands.Global.HeckeCharacterNormKernel

/-! # The lower character for negative lines -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.CompletionPadic Global.CMHalfWeight

/-- The quadratic norm character gives the negative restriction at every inert
prime and is determined at each finite place by the indicated local norm test. -/
def LateCMBaseStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [Algebra.IsQuadraticExtension K E],
    (∃ η : HeckeCharacter K, η.HasNormKernel E) ∧
    ∀ η : HeckeCharacter K, η.HasNormKernel E → η ^ 2 = 1 ∧ η.IsTrivialOnNorm E ∧
    ∀ (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal],
      (∀ δ : (FiniteCompletion E w)ˣ →ₜ* ℂˣ,
        (∀ x, δ (completionUnitInclusion v w x) = 1 ↔
          ∃ y : (FiniteCompletion E w)ˣ, Units.map (Algebra.norm (FiniteCompletion K v)) y = x) →
        ∀ x, δ (completionUnitInclusion v w x) = η.finiteComponent v x) ∧
      (Module.finrank (FiniteCompletion K v) (FiniteCompletion E w) = 1 →
        η.finiteComponent v = 1) ∧
      (Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal → η.IsUnramifiedAt v ∧
        (Module.finrank (FiniteCompletion K v) (FiniteCompletion E w) = 2 →
          ∀ x, η.finiteComponent v x =
            if Even ((padicField v).canonicalTopologicalData.orderHom x).toAdd then 1 else -1))

end Langlands.Endoscopy.Classification
