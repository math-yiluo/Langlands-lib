import Langlands.Stabilization.Descent.DescentMarking
import Langlands.Stabilization.Descent.ParameterDescent

/-! # The refined expansion of MW VII.5.1 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentMarking Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u

namespace DescentRefinement

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The comparison of VII.3.3 at one occurrence in the system. -/
structure Expansion (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  S : System.{u} F V
  P : S.Parameters
  R : P.Places
  D : P.Centralizers
  i : S.I
  H : ∀ j, Chambers (P.data j).source

namespace Expansion

variable (E : Expansion F V)

abbrev C := (E.P.data E.i).source
abbrev family := E.S.family E.i
abbrev Index := E.family.J ⊕ {_a : Unit // (E.S.input E.i).X.QuasiSplitInner}

def child : E.Index → E.S.Inner
  | .inl j => E.S.child E.i j
  | .inr h => ⟨E.i, h.property⟩

abbrev B (j : E.Index) := (E.P.data (E.child j).val).source

def outer : E.Index → Type
  | .inl j => (E.family.datum j).datum.Out
  | .inr _ => Unit

instance outerGroup (j : E.Index) : Group (E.outer j) := by
  cases j <;> unfold outer <;> infer_instance

def norm : (j : E.Index) → Stab (E.B j) → Stab E.C
  | .inl j => (E.P.norm E.i j).onStab
  | .inr _ => id

abbrev values (j : E.Index) := E.P.descended E.R E.D (E.child j)

abbrev Space := Dist (E.S.input E.i).ordinary

/-- The map already includes the original coefficient of the datum. -/
def weighted : (j : E.Index) → Dist (E.S.input (E.child j).val).ordinary →ₗ[ℂ] E.Space
  | .inl j => (E.family.term j).weightedMap
  | .inr _ => LinearMap.id

def term (x : Stab E.C) (j : E.Index) : E.Space :=
  E.weighted j (∑ᶠ y ∈ {y | E.norm j y = x}, E.values j y)

def Supported (x : Stab E.C) : Prop :=
  ∀ j, ({y | E.norm j y = x} ∩ Function.support (E.values j)).Finite

/-- The torus classes with their forgetful map and the stabilizer sequence
on p. 812. The raw pair map uses transported source coordinates. -/
structure Torus where
  T : Type
  [finite : Fintype T]
  [act : MulAction E.C.W T]
  q : T → E.Index
  onto : Function.Surjective q
  orbit : ∀ t, MulAction.orbit E.C.W t = {s | q s = q t}
  toOuter : ∀ t, MulAction.stabilizer E.C.W t →* E.outer (q t)
  surj : ∀ t, Function.Surjective (toOuter t)
  kernel : ∀ t, Nonempty ((toOuter t).ker ≃ (E.B (q t)).W)
  raw : ∀ t, Pair (E.B (q t)) → Pair E.C
  compatible : ∀ t q', (raw t q').classOf = E.norm (q t) q'.classOf

namespace Torus

attribute [instance] finite

variable {E} (L : E.Torus)

/-- Equations (5) and (6), with the factor from (4) inside `marked`. -/
def summand (p : Pair E.C) (t : L.T) : E.Space :=
  let j := L.q t
  (Nat.card (E.outer j) : ℂ) • E.weighted j
    (marked (E.H (E.child j).val) (E.H E.i) (L.raw t) (E.values j) p)

def refined (p : Pair E.C) : E.Space :=
  (weight (E.H E.i) p)⁻¹ • ∑ t, L.summand p t

end Torus
end Expansion
end DescentRefinement

/-- The orbit count, the average in VII.5.1, and the implication from the
proposition for individual pairs to the equality at a stable parameter. -/
def DescentRefinementStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : DescentRefinement.Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
    (∀ i, ContinuousWeyl (E.P.data i).source) → E.Supported x →
    (∀ j, Nat.card {t // L.q t = j} * Nat.card (E.B j).W * Nat.card (E.outer j) =
      Nat.card E.C.W) ∧
    (∀ t, (∑ᶠ p ∈ (E.H E.i).fibre x, L.summand p t) =
      ((Nat.card (E.outer (L.q t)) : ℂ) * Nat.card (E.B (L.q t)).W) • E.term x (L.q t)) ∧
    E.P.expansion E.R E.D E.i x =
      (Nat.card ((E.H E.i).fibre x) : ℂ)⁻¹ • ∑ᶠ p ∈ (E.H E.i).fibre x, L.refined p ∧
    ((∀ p ∈ (E.H E.i).fibre x, L.refined p = (E.P.data E.i).invariant x) →
      (E.P.data E.i).invariant x = E.P.expansion E.R E.D E.i x)

end Langlands.Stabilization.Descent
