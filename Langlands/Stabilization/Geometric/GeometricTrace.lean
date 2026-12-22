import Langlands.Stabilization.Geometric.CoefficientCase
import Langlands.Stabilization.Geometric.GeometricForms
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The full geometric trace and its orbital subtraction -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

/-- The invariant trace and the smaller stable traces in (10.1). The transfer
maps land in the stable quotients of the auxiliary test spaces. -/
structure GeometricTrace (A : CoefficientCase.{u,v,w,r} F) where
  invariant : A.T.space →ₗ[ℂ] ℂ
  transfer : ∀ e, A.T.space →ₗ[ℂ]
    ((A.C.proper.aux e).tests.space ⧸ (A.C.proper.aux e).basis.stablyNull)
  onMatch : ∀ e f g, (A.C.proper.aux e).Match f g →
    transfer e f = (A.C.proper.aux e).basis.stablyNull.mkQ g
  lower : ∀ e, ((A.C.proper.aux e).tests.space ⧸ (A.C.proper.aux e).basis.stablyNull) →ₗ[ℂ] ℂ

namespace GeometricTrace

variable {A : CoefficientCase.{u,v,w,r} F} (T : GeometricTrace A)

/-- Sum on the proper endoscopic data. -/
def proper : A.T.space →ₗ[ℂ] ℂ :=
  ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) • (T.lower e).comp (T.transfer e)

/-- The distribution `S^G`, before imposing any stability on the current group. -/
def residual (_h : A.G.toMultipleGroup.IsQuasiSplit) : A.T.space →ₗ[ℂ] ℂ :=
  T.invariant - T.proper

/-- The full `I^E` of (10.1)–(10.2). -/
def endoscopic : A.T.space →ₗ[ℂ] ℂ :=
  if A.G.toMultipleGroup.IsQuasiSplit then T.invariant else T.proper

/-- The auxiliary stable distribution evaluated before passing to the quotient. -/
def lowerValue (e : A.C.proper.reps.Index) (g : (A.C.proper.aux e).tests.space) : ℂ :=
  T.lower e ((A.C.proper.aux e).basis.stablyNull.mkQ g)

/-- Difference on the left of (10.3). -/
def endoscopicDifference (f : A.T.space) : ℂ :=
  T.endoscopic f - A.C.endoscopicForm orbital f

/-- Difference on the left of (10.4). -/
def residualDifference (h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space) : ℂ :=
  T.residual h f - A.C.residualForm orbital h f

/-- The combination (10.6) of the two differences. -/
def difference (f : A.T.space) : ℂ :=
  T.endoscopicDifference f -
    if h : A.G.toMultipleGroup.IsQuasiSplit then T.residualDifference h f else 0

end GeometricTrace

/-- The full geometric recursion, its uniqueness, evaluation on matched
tests and reduction of (10.6) to proper auxiliary differences. -/
def GeometricTraceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (T : GeometricTrace A),
    T.endoscopic = T.proper +
      (if h : A.G.toMultipleGroup.IsQuasiSplit then T.residual h else 0) ∧
    (A.G.toMultipleGroup.IsQuasiSplit → T.endoscopic = T.invariant) ∧
    (∀ (I : A.T.space →ₗ[ℂ] ℂ) (S : A.G.toMultipleGroup.IsQuasiSplit → A.T.space →ₗ[ℂ] ℂ),
      I = T.proper + (if h : A.G.toMultipleGroup.IsQuasiSplit then S h else 0) →
      (A.G.toMultipleGroup.IsQuasiSplit → I = T.invariant) → I = T.endoscopic ∧ S = T.residual) ∧
    (∀ e, ∀ g ∈ (A.C.proper.aux e).basis.stablyNull, T.lowerValue e g = 0) ∧
    (∀ f (g : ∀ e, (A.C.proper.aux e).tests.space),
      (∀ e, (A.C.proper.aux e).Match f (g e)) →
      T.proper f = (∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * T.lowerValue e (g e)) ∧
      (A.C.FormSupport orbital → A.C.proper.Matches →
        T.difference f = ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) *
          (T.lowerValue e (g e) - A.C.lowerForm orbital e (g e))))

end Langlands.Stabilization.Geometric
