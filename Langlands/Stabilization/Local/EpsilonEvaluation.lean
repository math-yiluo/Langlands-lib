import Langlands.Stabilization.Local.EpsilonPatch
import Mathlib.Algebra.BigOperators.Finprod

/-! # Evaluating almost compact orbital classes on geometric distributions -/

noncomputable section
open Filter Topology

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z

variable {M : LeviChart.{u,v,w}} {Y : Type z} [TopologicalSpace Y] {p : M.Index → Y}

/-- Only the values on geometric distributions are prescribed. -/
def Parameters.IsEvaluation (P : Parameters M p)
    (R : Dist M.orb.compact →ₗ[ℂ] Module.Dual ℂ M.orb.almost.Q) : Prop :=
  ∀ y, ∀ δ ∈ geometricAt M.orb.compact (Endoscopy.Weighted.classFilter p y),
    R δ = δ.comp (M.orb.component (P.height y))

/-- The extension is canonical on geometric distributions, given by a finite
sum over heights, and compatible with compact tests and regular evaluation. -/
def EvaluationStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) {Y : Type z} [TopologicalSpace Y] (p : M.Index → Y)
    (P : Parameters M p),
  (∃ R, P.IsEvaluation R) ∧
  ∀ R, P.IsEvaluation R →
    (∀ i, R (M.orb.compact.eval i) = M.orb.almost.eval i) ∧
    ∀ δ ∈ supportedOn M.orb.compact p Set.univ,
      Function.HasFiniteSupport (fun a => δ.comp (M.orb.component a)) ∧
      R δ = ∑ᶠ a, δ.comp (M.orb.component a) ∧
      ∀ f, R δ (M.orb.ofCompact f) = δ f

/-- The scalar functional of an almost compact class has the ordinary
Shalika property near each semisimple class. -/
def EvaluationGermStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) {Y : Type z} [TopologicalSpace Y] (p : M.Index → Y)
    (P : Parameters M p) (R), P.IsEvaluation R →
    ∀ (x : M.orb.almost.Q) (y : Y), ∀ᶠ δ in nearClasses M.orb.compact p {y},
      R (shalikaProjection M.orb.compact p {y} δ) x = R δ x

def EpsilonEvaluationStatement : Prop :=
  EvaluationStatement.{u,v,w,z} ∧
  (OrdinaryShalikaLaws.{u,w,z} → EvaluationGermStatement.{u,v,w,z})

end Langlands.Stabilization.Local.Epsilon
