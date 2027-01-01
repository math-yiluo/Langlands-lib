import Langlands.Stabilization.Descent.DescentTriples
import Langlands.Stabilization.Descent.ExceptionalParameters
import Langlands.Stabilization.Descent.DescentRootPlaces
import Langlands.Stabilization.Descent.AdjointClasses

/-! # A central endoscopic pair before formation of the triples of MW VII.5.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentChild

open Global GroupScheme GeometricCoefficients StableParameters StableCorrespondence
open TwistedElliptic DescentRefinement

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Geometric torus readings for the inner space. The pinned action is trivial,
while the rational chart may have a nontrivial inner twisting automorphism. -/
structure Readout {A : Input F V} (P : A.Parameters) where
  torus : P.source.T →* Geom A.G
  origin : P.source.E → Geom A.G
  inner : P.source.theta = 1
  translate : ∀ z : P.source.Z, ∀ e, origin (z • e) = torus z.val * origin e
  pinned : ∀ e (g : Geom A.G), origin e * A.G.affinePointsTarget A.X.twist.hom _ g = g * origin e
  read : ∀ O : A.X.space.Class, ∃ (a : A.Point) (r : Pair P.source) (t : P.source.T)
    (e : P.source.E) (g : Geom A.G), A.X.space.orbit a = O.val ∧
    r.classOf = P.chi O ∧ P.source.present t e = r.mu ∧
    endpoint A.X.twist a.val g = torus t * origin e

/-- The inner chart and the outside comparisons in the same expansion. -/
structure Geometry (E : Expansion.{u} F V) (j : E.family.J) where
  chart : Readout (E.P.data (E.child (.inl j)).val)
  outside : E.P.OutsideChanges E.R
  roots : DescentRootPlaces.Charts outside

/-- The child is eligible at a fixed set of places containing the bad places
of the parent with its level. No normalization of the child is needed. -/
def EligibilityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (j : E.family.J) (_ : Geometry E j)
    (p : Pair E.C) (q : Pair (E.B (.inl j))),
    E.C.central p.mu = ⊤ → (E.R E.i).GoodLevel p.classOf →
    FixedOrigin (E.B (.inl j)) q.mu → (∀ σ, q.omega σ = 1) →
    (E.P.norm E.i j).torus q.mu = p.mu → E.eligible (.inl j) q.classOf

end Langlands.Stabilization.Descent.DescentChild
