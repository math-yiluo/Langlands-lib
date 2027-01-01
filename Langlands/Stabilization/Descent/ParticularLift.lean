import Langlands.Stabilization.Descent.DescentTriples
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The central parameter above a particular twist in MW VII.9.7 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement

universe u

namespace ParticularLift

variable {F : Type} [Field F]

/-- Comparison at one pair of origins. The torus map runs from the twisted
group to the endoscopic group, opposite to the parameter change. -/
structure Comparison {B C : Coordinates F} (f : Change B C) where
  ξ : C.T →* B.T
  e : C.E
  e' : B.E
  origins : ∀ x : C.E, ∃ z : C.Z, x = z • e
  centre : ∀ z : C.Z, ξ z.val ∈ B.Z
  parameter : ∀ t, f.torus (B.present (ξ t) e') = C.present t e
  roots : ∀ a, ¬ C.typeThree a → ∃ b, ¬ B.typeThree b ∧ f.weyl (B.reflection b) = C.reflection a

variable [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}

/-- Reindex a pair by equality of the forgetful indices. -/
def reindex {j : E.family.J} {k : E.Index} (h : k = .inl j)
    (q : Pair (E.B (.inl j))) : Pair (E.B k) :=
  h.symm ▸ q

/-- The raw lift before imposing ellipticity and the level condition. -/
def Raw (K : E.Torus) (p : Pair E.C) (t : K.T) (r : Pair (E.B (K.q t))) : Prop :=
  r ∈ lifts (E.H (E.child (K.q t)).val) (E.H E.i) (K.raw t) p ∧
  FixedOrigin (E.B (K.q t)) r.mu ∧ (∀ σ, r.omega σ = 1) ∧
  (E.B (K.q t)).central r.mu = ⊤ ∧ Nonempty ((E.B (K.q t)).W ≃ E.C.W) ∧
  ∀ x, (K.raw t x).mu = p.mu → x.mu = r.mu

end ParticularLift

open ParticularLift

/-- Construct the central child first at the family index, then on every
torus representative above it. The Weyl map is the one in the given change. -/
def ParticularLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (K : E.Torus) (j : E.family.J) (p : Pair E.C),
    FullCentre E.C → p.classOf ∈ (E.P.data E.i).exceptional → (E.H E.i).Normalized p →
    Comparison (E.P.norm E.i j) →
    FixedOrigin E.C p.mu ∧ E.C.central p.mu = ⊤ ∧ (∀ σ, p.omega σ = 1) ∧
    Function.Bijective (E.P.norm E.i j).weyl ∧
    ∃ q : Pair (E.B (.inl j)), FixedOrigin (E.B (.inl j)) q.mu ∧
      (∀ σ, q.omega σ = 1) ∧ (E.P.norm E.i j).torus q.mu = p.mu ∧
      (E.P.norm E.i j).onStab q.classOf = p.classOf ∧
      ∀ (t : K.T) (h : K.q t = .inl j), Raw K p t (reindex (E := E) h q)

end Langlands.Stabilization.Descent
