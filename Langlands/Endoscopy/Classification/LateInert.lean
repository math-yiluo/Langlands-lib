import Langlands.Endoscopy.Classification.LateProjection
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap

/-! # The quadratic Weil subgroup at inert auxiliary primes -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension
namespace Langlands.Endoscopy.Classification
open Langlands.Global Global.CompletionPadic LocalClassField LocalFactor.RankOne
open ClassFieldTheory.Global.RelativeWeilGroup

namespace Late
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]

local instance completionInert : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
  FiniteCompletion.isNonarchimedeanLocalField v

/-- Identify the quadratic kernel with the actual upper Weil group and compare the two
geometric projections by the norm. -/
def InertAt (p : ProjectionAt v) (η : Quadratic (Wv v)) : Prop :=
  ∃ (α : SeparableClosure (FiniteCompletion K v) ≃ₐ[FiniteCompletion K v]
        AlgebraicClosure (FiniteCompletion K v))
    (h : Wv v ≃ₜ* Weil.Local.localWeilGroup (padicField v))
    (j : Weil.Local.localWeilGroup (towerPadicField v w) ≃ₜ* η.val.ker)
    (e : ReciprocityCandidate (towerPadicField v w)),
    GeometricWeilReciprocityRelation _ (towerPadicField v w).canonicalTopologicalData e ∧
    (∀ x, Weil.Local.localProjection (padicField v) (h x) = α.autCongr
      (Weil.Local.SepClosed.localProjection (FiniteCompletion K v)
        (SeparableClosure (FiniteCompletion K v)) x)) ∧
    (∀ x, Weil.Local.localDegree (padicField v) (h x) = degreeAt v x) ∧
    (∀ y, h (j y).val = completionWeilMap v w y) ∧
    (∀ y, degreeAt v (j y).val = Weil.Local.localDegree (towerPadicField v w) y ^ 2) ∧
    (∀ y, p.ab (j y).val = Units.map (Algebra.norm (FiniteCompletion K v))
        (reciprocityUnits (towerPadicField v w) e y)) ∧
    ∀ x, x ∈ η.val.ker ↔ ∃ z : (FiniteCompletion E w)ˣ,
      Units.map (Algebra.norm (FiniteCompletion K v)) z = p.ab x

end Late

open Late in
/-- Comparison for each unramified place of local degree two. -/
def LateInertStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal →
    Module.finrank (FiniteCompletion K v) (FiniteCompletion E w) = 2 →
    ∀ (p : ProjectionAt v), GeometricAt v p → ∀ η : Quadratic (Wv v),
      (∀ x, x ∈ η.val.ker ↔ Even (degreeAt v x).toAdd) → InertAt v w p η

end Langlands.Endoscopy.Classification
