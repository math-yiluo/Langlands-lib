import Langlands.Stabilization.Descent.ClassSupport
import Langlands.Global.PrimitiveAdelicHeight

/-! # Two finiteness results for stable classes in MW VI.5.9 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Global.AdelicGroupPoints GroupScheme StableCorrespondence TwistedElliptic

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

def SameOrbit {k : Type} [Field k] (B : Space k) (p q : B.Point) : Prop :=
  ∃ x, endpoint B.twist p.val x = geometricPoint q.val

namespace Input

variable (A : Input F V)

def Crosses (O : A.Class) (C : Set A.Product) : Prop :=
  ∃ p ∈ members O, A.realization p ∈ C

abbrev Outside := ∀ v : {v : Place F // v ∉ V}, ↥(A.levelGroup v.val)

/-- Use the given coordinates on the coset `Kᵥ ξᵥ` at each omitted place. -/
def Represents (k : A.Outside) (a : A.Point) : Prop :=
  ∀ v : {v : Place F // v ∉ V}, ∃ g : PlaceGroupPoints F A.G v.val,
    g * A.diagonal a v.val *
      (A.G.affinePointsTarget A.X.twist.hom (placeCompletion F v.val) g)⁻¹ =
        (k v).val * A.origin v.val

/-- Continuous adelic invariants which separate the geometric orbits at `V`
and take principal values on local conjugates of a common rational point. -/
structure Invariants where
  n : ℕ
  eval : A.Product × A.Outside → PrimitiveAdelicHeight.Vector F n
  continuous : Continuous eval
  principal : ∀ (O : A.Class) (p : Points A.X.space V), p ∈ members O →
    ∀ a : A.Point, A.Projects a (members O) → ∀ k, A.Represents k a →
      eval (A.realization p, k) ∈ Set.range (PrimitiveAdelicHeight.rational F n)
  separates : ∀ (p q : Points A.X.space V) (k l : A.Outside),
    eval (A.realization p, k) = eval (A.realization q, l) →
    ∀ v : V, SameOrbit (atCompletion A.X.space v.val) (p v) (q v)

def IntegralClasses (C : Set A.Product) : Set A.Class :=
  {O | A.Crosses O C ∧ ∃ a : A.Point, A.Projects a (members O) ∧ A.IntegralOutside a}

end Input

/-- The invariant and endoscopic finiteness steps in the proof of VI.5.9 (1). -/
def ClassFinitenessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A : Input F V),
    (A.GoodLevels → Nonempty A.Invariants →
      ∀ C, IsCompact C → (A.IntegralClasses C).Finite) ∧
    ∀ (B : Input F V) (D : Charts A.X.space B.X.space V) (P : B.Class),
      {O : A.Class | P ∈ endoscopicClasses D O}.Finite

end Langlands.Stabilization.Descent.GeometricCoefficients
