import Langlands.Stabilization.Descent.ParticularInclusion
import Langlands.Stabilization.Descent.ParticularDual
import Langlands.Stabilization.Descent.ParticularCentre
import Langlands.Stabilization.Descent.ParticularLiftComparison
import Langlands.Stabilization.Descent.ParticularProjection
import Langlands.Stabilization.Descent.DescentChild

/-! # The forward maximal term at one occurrence of MW VII.9.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentRefinement GeometricCoefficients
open ParticularLift ParticularProjection Endoscopy.MW Endoscopy.Parameter

universe u v w r

namespace ParticularForward

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C}

/-- The two geometric comparisons at a family index, both for the given
child. No parameter or lift in the child is part of these data. -/
structure Child (A : Framed (E.S.input E.i).X E.C) (j : E.family.J) where
  frame : Framed (E.S.input (E.child (.inl j)).val).X (E.B (.inl j))
  aligned : Aligned A frame (E.P.norm E.i j)
  geometry : DescentChild.Geometry E j

/-- The distinguished ordinary index for this comparison, including its
uniqueness among all indices labelled by the unit element. -/
def Projects {A : Framed (E.S.input E.i).X E.C} (z : K.Triple p)
    (C : DescentComparison.Data.{u,v,w,r} K p) (B : Labels C A.frame.T) : Prop :=
  ∃ h₀ : C.Y.H, C.π z = h₀ ∧ (B.label h₀).s = 1 ∧ (B.label h₀).group = B.D.group ∧
    ∀ h, (B.label h).s = 1 → h = h₀

/-- The triple is chosen before the test-dependent comparison. The section
can be the one used to transport the raw maps of the torus expansion. -/
def Lifted (K : E.Torus) (p : Pair E.C) (A : Framed (E.S.input E.i).X E.C)
    (N : A.frame.T.MatrixTwist (E.S.input E.i).X.L.n) (j : E.family.J)
    (x : ComplexGL (E.S.input E.i).X.L.n) : Prop :=
  ∃ a : Position E N j, a.x = x ∧ a.s = 1 ∧
    ∀ b : E.Index → K.T, (∀ i, K.q (b i) = i) →
    ∃ z : K.Triple p, z.1 = b (.inl j) ∧ K.q z.1 = .inl j ∧ Raw K p z.1 z.2.val ∧
      ∀ (C : DescentComparison.Data.{u,v,w,r} K p) (B : Labels C A.frame.T) rest,
        B.Reads (a.mark K b rest) → Projects (A := A) z C B

end ParticularForward

open ParticularForward

/-- Forward inclusion and the central admissible lift for the given maximal
extension, with a common parent chart for the dual and parameter calculations. -/
def ParticularForwardStatement : Prop :=
  ParticularInclusionStatement.{u} → ParticularTargetStatement → MatrixRootsStatement →
  NormGaloisStatement.{0} → DiagramApproximationStatement.{0} →
  PrenormParameters.ParticularCentreStatement → ParticularLiftComparisonStatement →
  ParticularLiftStatement.{u} → DescentChild.EligibilityStatement.{u} →
  ParticularProjectionStatement.{u,v,w,r} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (K : E.Torus) (p : Pair E.C),
    let I := E.S.input E.i
    ∀ (M : ParticularDual.Maximal I.X) (A : Framed I.X E.C)
      (N : A.frame.T.MatrixTwist I.X.L.n),
      N.lift = I.X.dualTwist → M.Rigid → I.relevant = ParticularInclusion.geometric I.X →
      ParticularInclusion.Normalized I.X V → ParticularInclusion.Charts I.X M.D →
      p.classOf ∈ (E.P.data E.i).exceptional → (E.H E.i).Normalized p →
      (E.R E.i).GoodLevel p.classOf →
      (∀ j, (E.family.datum j).Equivalent M.D → Nonempty (Child A j)) →
      I.Included M.D ∧ (∃! j, (E.family.datum j).Equivalent M.D) ∧
      E.C.central p.mu = ⊤ ∧ (∀ σ, p.omega σ = 1) ∧
      (∃ b : E.Index → K.T, ∀ i, K.q (b i) = i) ∧
      ∀ j x, (E.family.datum j).IsEquivalence M.D x →
        Function.Bijective (E.P.norm E.i j).weyl ∧ Lifted.{u,v,w,r} K p A N j x

end Langlands.Stabilization.Descent
