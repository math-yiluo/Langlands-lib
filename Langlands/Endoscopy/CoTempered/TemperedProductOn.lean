import Langlands.Endoscopy.CoTempered.TemperedProduct
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnStatement

/-! # From same-Levi operators on the specified parabolics to the tempered rectangle -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r w
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B C : Inducing.{g,r} G}

namespace WeylValue

/-- Three presentations in common section coordinates. The two ways of
reading the last target differ by the canonical map coming from the
product of lifts. There is no equality of Weyl operators in these data. -/
inductive ProductOn : WeylValue A B → WeylValue B C → WeylValue A C → Prop where
  | mk {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
      (p : LiftProduct a b w) {V : Type r} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ D.M V) (R : SameLeviFamily D.M π)
      (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ κ : ℂ)
      (s : A.act.Equiv (D.ind π)) (m : B.act.Equiv (E.ind (a.act π)))
      (t : (F.ind (w.act π)).Equiv C.act) (t' : (F.ind (b.act (a.act π))).Equiv C.act)
      (align : ∀ f, t' f = t (F.map (p.cast π) f))
      (mul : (R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback)
      (conj : (p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
        (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1))
      (scalar : p.LeftCocycle p.transports_pullback b.transports_pullback
        w.transports_pullback π κ₁ κ₂ κ) :
      ProductOn ⟨D, E, a, V, π, R, κ₁, s, m.symm⟩ ⟨E, F, b, V, a.act π, R', κ₂, m, t'⟩
        ⟨D, F, w, V, π, R, κ, s, t⟩

set_option maxHeartbeats 800000 in
theorem ProductOn.comp (law : NormalizedProductOnStatement.{g,r})
    {x : WeylValue A B} {y : WeylValue B C} {z : WeylValue A C} (h : ProductOn x y z) :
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

/-- Each multiplication may use its own section coordinates. Only the
operators have to agree with the chosen values on the three edges. -/
def Compatible (x : WeylValue A B) (y : WeylValue B C) (z : WeylValue A C) : Prop :=
  ∃ x' y' z', ProductOn (A := A) (B := B) (C := C) x' y' z' ∧
    x.op = x'.op ∧ y.op = y'.op ∧ z.op = z'.op

theorem ProductOn.compatible {x : WeylValue A B} {y : WeylValue B C} {z : WeylValue A C}
    (h : ProductOn x y z) : Compatible x y z := ⟨_, _, _, h, rfl, rfl, rfl⟩

theorem Compatible.comp (law : NormalizedProductOnStatement.{g,r})
    {x : WeylValue A B} {y : WeylValue B C} {z : WeylValue A C} (h : Compatible x y z) :
    y.op.comp x.op = z.op := by
  obtain ⟨_, _, _, hp, hx, hy, hz⟩ := h
  rw [hx, hy, hz, hp.comp law]

end WeylValue

/-- A partial assignment of normalized Weyl data, closed under lift
products in compatible coordinates. Availability is a proposition, so
one presentation is used for each fixed source, target and Weyl element. -/
structure WeylSystemOn (G : Type g) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (W : Type w) [Group W] where
  available : Inducing.{g,r} G → Inducing.{g,r} G → W → Prop
  value : ∀ {A B u}, available A B u → WeylValue A B
  product : ∀ {A B C u v} (x : available A B u) (y : available B C v),
    ∃ z : available A C (v * u), WeylValue.Compatible (value x) (value y) (value z)

namespace WeylSystemOn
variable {W : Type w} [Group W] (S : WeylSystemOn.{g,r,w} G W)

def Represents {A B : Inducing.{g,r} G} (u : W) (f : A.act.IntertwiningMap B.act) : Prop :=
  ∃ x : S.available A B u, f = (S.value x).op

def system (law : NormalizedProductOnStatement.{g,r}) : Multiplicative.{g,r,w} G W where
  graph := S.Represents
  unique := by
    rintro A B u f h ⟨x, rfl⟩ ⟨y, rfl⟩
    rfl
  comp := by
    rintro A B C u v f h ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := S.product x y
    exact ⟨z, hz.comp law⟩

theorem tempered (law : NormalizedProductOnStatement.{g,r}) (X : Rectangle.{g,r} G) (w₁ w₂ u : W)
    (a : S.Represents w₂ X.reorder) (b : S.Represents w₁ X.long)
    (c : S.Represents u X.bottom) (d : S.Represents (w₂⁻¹ * u * w₂) X.sorted)
    (e : S.Represents w₂ X.reorder') (f : S.Represents w₁ X.long') :
    X.TemperedValues w₁ w₂ u := ⟨S.system law, a, b, c, d, e, f⟩

end WeylSystemOn
end Langlands.Endoscopy.CoTempered.MainDiagram
