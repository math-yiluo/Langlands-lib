import Langlands.Endoscopy.Classification.LateAuxiliary
import Langlands.ClassFieldTheory.Local.WeilReciprocityStatement

/-! # Geometric reciprocity for the ordinary auxiliary families -/

noncomputable section
set_option autoImplicit false
open scoped NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.CompletionPadic LocalClassField Weil.Local.SepClosed

namespace Late
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

local instance completionProjection : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
  FiniteCompletion.isNonarchimedeanLocalField v

/-- Geometrically normalized reciprocity after changing the closure of the completion. -/
def GeometricAt (p : ProjectionAt v) : Prop :=
  ∃ (α : SeparableClosure (FiniteCompletion K v) ≃ₐ[FiniteCompletion K v]
        AlgebraicClosure (FiniteCompletion K v))
    (h : Wv v ≃ₜ* Weil.Local.localWeilGroup (padicField v))
    (e : WeilReciprocityCandidate (topologicalData v) (Weil.Local.localResidueDegree (padicField v))),
    GeometricWeilReciprocityRelation (padicField v) (topologicalData v) e ∧
    (∀ w, Weil.Local.localProjection (padicField v) (h w) =
      α.autCongr (localProjection (FiniteCompletion K v) (SeparableClosure (FiniteCompletion K v)) w)) ∧
    (∀ w, Weil.Local.localDegree (padicField v) (h w) = degreeAt v w) ∧
    ∀ w, p.ab w = e (WeilQuotients.projection (Weil.Local.localResidueDegree (padicField v)) (h w))

end Late

/-- Each finite place supplies the local projection used for the determinant prescription. -/
def LateProjectionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : FinitePlace K),
    ∃ p : Late.ProjectionAt v, Late.GeometricAt v p

end Langlands.Endoscopy.Classification
