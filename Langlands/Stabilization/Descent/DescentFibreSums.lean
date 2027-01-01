import Langlands.Stabilization.Descent.DescentSummand
import Langlands.Stabilization.Descent.DescentEndpoint
import Langlands.Stabilization.Descent.DescentReciprocal

/-! # Separate descent sums on a full central Weyl subgroup -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement DescentCorrection DescentComparison
open scoped Classical

universe u v w r

namespace DescentFibreSums

/-- Counting, the transfer sum and rational descent at the parent. -/
structure Inputs : Prop where
  chambers : ChamberParametersStatement
  fibre : ChamberFibreStatement
  marking : DescentMarkingStatement.{0}
  refinement : DescentRefinementStatement.{u}
  triples : DescentTriplesStatement.{u,v,w}
  representatives : DescentRepresentativesStatement
  uniform : DescentUniformStatement.{v,0,0}
  assembly : DescentAssemblyStatement.{v,w}
  identity : DescentIdentityStatement.{r}
  elimination : DescentEliminationStatement.{v,w,r}
  cover : DescentCoverStatement.{v,w,r}
  components : DescentComponentsStatement
  fixed : DescentFixedStatement
  conjugacy : DescentConjugacyStatement
  final : DescentFinalStatement.{v,w,r}
  xi : DescentXiStatement.{u}

end DescentFibreSums

/-- The full central Weyl subgroup gives a singleton fibre. Compute the two sums
on that fibre before using correspondence for any of the nonstandard triples. -/
def DescentFibreSumsStatement : Prop :=
  DescentFibreSums.Inputs.{u,v,w,r} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (K : E.Torus) (p : Pair E.C),
    (E.H E.i).Normalized p → E.C.central p.mu = ⊤ →
    (∀ i, ContinuousWeyl (E.P.data i).source) → E.FiniteClasses p.classOf →
    (E.H E.i).fibre p.classOf = {p} ∧ (E.H E.i).fix p = {1} ∧
    Nat.card (E.C.central p.mu) = Nat.card E.C.W ∧
    (∀ t, (K.admissible p t).Finite) ∧
    ∀ [∀ t, Fintype (K.admissible p t)] (B : Data.{u,v,w,r} K p)
      (f : (E.S.input E.i).ordinary.Q),
      B.Geometry → Arithmetic B f → (∀ z, ∃ b, DescentSummand.Cover B z f b) →
      DescentReciprocal.expansion E.P E.R E.D E.i p.classOf f =
        (weight (E.H E.i) p)⁻¹ * ∑ z, DescentEndpoint.adjusted K p z f ∧
      (E.P.data E.i).invariant p.classOf f =
        (weight (E.H E.i) p)⁻¹ * ∑ z, DescentSummand.invariant B z

end Langlands.Stabilization.Descent
