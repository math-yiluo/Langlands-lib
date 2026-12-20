import Langlands.Endoscopy.CoTempered.UpperRectangle
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductStatement

/-! # From same-Levi operators to the tempered rectangle -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r w
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B C : Inducing.{g,r} G}

/-- A normalized Weyl operator in coordinates of the source and target
inductions. The scalar belongs to the left translation. -/
structure WeylValue (A B : Inducing.{g,r} G) where
  D : Parabolic G
  E : Parabolic G
  a : Lift D E
  V : Type r
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ D.M V
  R : SameLeviFamily D.M π
  κ : ℂ
  source : A.act.Equiv (D.ind π)
  target : (E.ind (a.act π)).Equiv B.act

attribute [instance] WeylValue.add WeylValue.mod

namespace WeylValue

def op (x : WeylValue A B) : A.act.IntertwiningMap B.act :=
  x.target.toIntertwiningMap.comp
    ((x.a.normalizedOperator x.π x.R x.κ).comp x.source.toIntertwiningMap)

/-- Three presentations in common section coordinates. The two ways of
reading the last target differ by the canonical map coming from the
product of lifts. There is no equality of Weyl operators in these data. -/
inductive Product : WeylValue A B → WeylValue B C → WeylValue A C → Prop where
  | mk {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
      (p : LiftProduct a b w) {V : Type r} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ D.M V) (R : SameLeviFamily D.M π)
      (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ κ : ℂ)
      (s : A.act.Equiv (D.ind π)) (m : B.act.Equiv (E.ind (a.act π)))
      (t : (F.ind (w.act π)).Equiv C.act) (t' : (F.ind (b.act (a.act π))).Equiv C.act)
      (align : ∀ f, t' f = t (F.map (p.cast π) f))
      (mul : R.Multiplicative) (conj : SameLeviFamily.Conjugates a R R')
      (scalar : p.LeftCocycle p.transports_pullback b.transports_pullback
        w.transports_pullback π κ₁ κ₂ κ) :
      Product ⟨D, E, a, V, π, R, κ₁, s, m.symm⟩ ⟨E, F, b, V, a.act π, R', κ₂, m, t'⟩
        ⟨D, F, w, V, π, R, κ, s, t⟩

set_option maxHeartbeats 800000 in
theorem Product.comp (law : NormalizedProductStatement.{g,r})
    {x : WeylValue A B} {y : WeylValue B C} {z : WeylValue A C} (h : Product x y z) :
    y.op.comp x.op = z.op := by
  cases h with
  | @mk D E F a b w p V _ _ π R R' κ₁ κ₂ κ s m t t' align mul conj scalar =>
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change t' (b.normalizedOperator (a.act π) R' κ₂
      (m (m.symm (a.normalizedOperator π R κ₁ (s f))))) = t (w.normalizedOperator π R κ (s f))
    have hm (v) : m (m.symm v) = v := m.toLinearEquiv.apply_symm_apply _
    rw [hm, align, law p π R R' κ₁ κ₂ κ mul conj scalar]
    rfl

end WeylValue

/-- A partial assignment of normalized Weyl data, closed under lift
products in compatible coordinates. Availability is a proposition, so
one presentation is used for each fixed source, target and Weyl element. -/
structure WeylSystem (G : Type g) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (W : Type w) [Group W] where
  available : Inducing.{g,r} G → Inducing.{g,r} G → W → Prop
  value : ∀ {A B u}, available A B u → WeylValue A B
  product : ∀ {A B C u v} (x : available A B u) (y : available B C v),
    ∃ z : available A C (v * u), WeylValue.Product (value x) (value y) (value z)

namespace WeylSystem
variable {W : Type w} [Group W] (S : WeylSystem.{g,r,w} G W)

def Represents {A B : Inducing.{g,r} G} (u : W) (f : A.act.IntertwiningMap B.act) : Prop :=
  ∃ x : S.available A B u, f = (S.value x).op

def system (law : NormalizedProductStatement.{g,r}) : Multiplicative.{g,r,w} G W where
  graph := S.Represents
  unique := by
    rintro A B u f h ⟨x, rfl⟩ ⟨y, rfl⟩
    rfl
  comp := by
    rintro A B C u v f h ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := S.product x y
    exact ⟨z, hz.comp law⟩

theorem tempered (law : NormalizedProductStatement.{g,r}) (X : Rectangle.{g,r} G) (w₁ w₂ u : W)
    (a : S.Represents w₂ X.reorder) (b : S.Represents w₁ X.long)
    (c : S.Represents u X.bottom) (d : S.Represents (w₂⁻¹ * u * w₂) X.sorted)
    (e : S.Represents w₂ X.reorder') (f : S.Represents w₁ X.long') :
    X.TemperedValues w₁ w₂ u := ⟨S.system law, a, b, c, d, e, f⟩

end WeylSystem
end Langlands.Endoscopy.CoTempered.MainDiagram
