import Langlands.Stabilization.Global.StandardTraceInterpolation
import Langlands.Stabilization.Global.StandardFourier
import Langlands.Analysis.TraceClassIdealStatement

/-! # Integrating conjugate lifted actions on ordinary tests -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe i z y b l

variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  {M : HaarData H} {N : HaarData H'} {Q U : Submodule ℂ (H → ℂ)} {V : Submodule ℂ (H' → ℂ)}

/-- Transport at the group level, allowing a phase for the choice of lift. -/
def LiftedTrace.Transport (T : LiftedTrace.{y} M Q) (S : LiftedTrace.{b} N V)
    (r : S.extension) (σ : H ≃ₜ* H') (a : ℂ) : Prop :=
  (letI := M.measurable
   letI := N.measurable
   MeasurePreserving σ M.vol N.vol) ∧
  ∃ I : S.induction.V ≃L[ℂ] T.induction.V, ∀ x ξ,
    T.R T.lift (T.induction.π x (I ξ)) = a • I (S.R r (S.induction.π (σ x) ξ))

/-- Ordinary inducing blocks for a list of outer orbits. The lift on
an orbit representative is transported to each row before integration. -/
structure StandardTraces.Blocks {I : Type i} (A : StandardTraces.{i,z} M U I)
    (T : I → LiftedTrace.{y} M Q) where
  B : A.B → InducingBlock.{b,l} M U
  label : ∀ j, (B j).Label ≃ (A.block j).Label
  lift : ∀ j, ↥(A.block j).selected → (B j).total.extension
  dual : ∀ j r a, RGroup.trace a (lift j r)⁻¹ = RGroup.trace (label j a) r.val⁻¹
  composition : ∀ j a f, (B j).standard a f = A.standard ⟨j,label j a⟩ f
  symmetric : ∀ f, A.average f ∈ Q
  transport : ∀ i ω, let r := A.row i ω
    (T i).Transport (B r.1).total (lift r.1 r.2) (A.action ω) 1

/-- Finite sums of pullbacks and the ordinary standard character model for
outer averages. The common Haar normalization is specified by transport. -/
def LiftedAverageStatement : Prop :=
  TraceClassIdealStatement.{y,y} → OperatorTraceLinearityStatement.{y} →
  OperatorTraceCyclicityStatement.{b,y} →
  (∀ {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    {M : HaarData H} {N : HaarData H'} {Q : Submodule ℂ (H → ℂ)} {V : Submodule ℂ (H' → ℂ)}
    (T : LiftedTrace.{y} M Q) {J : Type} [Fintype J] (S : J → LiftedTrace.{b} N V)
    (r : ∀ j, (S j).extension) (σ : J → H ≃ₜ* H') (a c : J → ℂ),
    (∀ j, T.Transport (S j) (r j) (σ j) (a j)) → ∀ (f : J → V) (g : Q),
    (∀ x, g.val x = ∑ j, c j * (f j).val (σ j x)) →
    T.value g = ∑ j, c j * (a j * (S j).atLift (r j) (f j))) ∧
  (StandardFourierStatement.{b,l} → RGroup.TraceStatement.{0,0,b,l} →
    ∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
      {Q U : Submodule ℂ (H → ℂ)} {I : Type i} (A : StandardTraces.{i,z} M U I)
      (T : I → LiftedTrace.{y} M Q), A.Blocks.{i,z,y,b,l} T → A.Realizes T)

end Langlands.Stabilization.Global
