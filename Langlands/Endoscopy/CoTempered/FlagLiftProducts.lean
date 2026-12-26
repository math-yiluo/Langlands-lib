import Langlands.Endoscopy.CoTempered.PacketProducts
import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactorsProof
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Products of literal lifts on a common inducing space -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B C : Inducing.{g,r} G}
  {V : Type r} [AddCommGroup V] [Module ℂ V]

namespace FlagLiftProducts
section Coordinates
variable {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
  {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V} {τ : Representation ℂ F.M V}

/-- Literal multiplication of representatives gives the trivial central
discrepancy, even when the representatives themselves are nontrivial. -/
def literal (hr : w.rep = b.rep * a.rep) : LiftProduct a b w :=
  ⟨1, (Subgroup.center D.M).one_mem, by rw [hr, Subgroup.coe_one, mul_one]⟩

theorem scalar (hr : w.rep = b.rep * a.rep) (π : Representation ℂ D.M V) (c d : ℂ) :
    (literal hr).LeftCocycle (literal hr).transports_pullback b.transports_pullback
      w.transports_pullback π c d (d * c) := by
  apply (literal hr).leftCocycle_of_scalar π _ _ _ (n := 1) one_ne_zero
  · simp [literal]
  · intro v
    simp [literal, mul_comm]

def output {π' : Representation ℂ E.M V} (m : B.act.Equiv (E.ind σ))
    (h : σ = π') : (E.ind π').Equiv B.act := h ▸ m.symm

theorem output_eval {π' : Representation ℂ E.M V} (m : B.act.Equiv (E.ind σ))
    (h : σ = π') (f : E.sections π') (g : G) :
    E.eval σ (m (output m h f)) g = E.eval π' f g := by
  subst π'
  exact congrArg (fun x => E.eval σ x g) (m.toLinearEquiv.apply_symm_apply f)

/-- Use an equality of transported actions on the common inducing vector
space to identify the target of a normalized operator. -/
def value (s : A.act.Equiv (D.ind π)) (m : B.act.Equiv (E.ind σ))
    (a : Lift D E) (h : σ = a.act π) (R : SameLeviFamily D.M π) (c : ℂ) :
    WeylValue A B :=
  ⟨D, E, a, V, π, R, c, s, output m h⟩

def transported (h : σ = a.act π) (S : SameLeviFamily E.M σ) :
    SameLeviFamily E.M (a.act π) := h ▸ S

theorem product (s : A.act.Equiv (D.ind π)) (m : B.act.Equiv (E.ind σ))
    (t : C.act.Equiv (F.ind τ)) (hr : w.rep = b.rep * a.rep)
    (ha : σ = a.act π) (hb : τ = b.act σ) (hw : τ = w.act π)
    (R : SameLeviFamily D.M π) (S : SameLeviFamily E.M σ)
    (mul : (R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback)
    (conj : ((literal hr).transports_pullback.left π 1).comp (R a.pullback w.pullback) =
      (transported ha S E.toLevi b.pullback).comp (a.transports_pullback.left π 1))
    (c d : ℂ) :
    WeylValue.ProductOn (value s m a ha R c) (value m t b hb S d)
      (value s t w hw R (d * c)) := by
  subst σ
  refine WeylValue.ProductOn.mk (literal hr) π R S c d (d * c) s m (output t hw)
    (output t hb) ?_ mul conj (scalar hr π c d)
  intro f
  apply t.toLinearEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (output_eval t hb f g).trans (output_eval t hw (F.map ((literal hr).cast π) f) g).symm

end Coordinates

/-- At each vertex, only a specified set of parabolics is used in
same-Levi multiplication. -/
structure Model (V : Type r) [AddCommGroup V] [Module ℂ V] (A : Inducing.{g,r} G) where
  D : Parabolic G
  π : Representation ℂ D.M V
  coordinates : A.act.Equiv (D.ind π)
  R : SameLeviFamily D.M π
  flags : Set (LeviParabolic D.M)
  source : D.toLevi ∈ flags
  mul : R.MultiplicativeOn flags

/-- The action, parabolic membership and conjugation tests for a
representative. No equality of normalized Weyl operators is required. -/
structure Move (X : Model V A) (Y : Model V B) (g : G) where
  a : Lift X.D Y.D
  rep : a.rep = g
  act : Y.π = a.act X.π
  target : a.pullback ∈ X.flags
  conjugates : ∀ (Q : LeviParabolic X.D.M) (Q' : LeviParabolic Y.D.M),
    Q ∈ X.flags → Q' ∈ Y.flags → ∀ h : a.Transports Q Q',
    (h.left X.π 1).comp (X.R a.pullback Q) =
      (transported act Y.R Y.D.toLevi Q').comp (a.transports_pullback.left X.π 1)

namespace Move
variable {X : Model V A} {Y : Model V B} {Z : Model V C} {g h : G}
  (u : Move X Y g)

def ofConjugates (a : Lift X.D Y.D) (ha : a.rep = g) (e : Y.π = a.act X.π)
    (ht : a.pullback ∈ X.flags)
    (conj : SameLeviFamily.Conjugates a X.R (transported e Y.R)) : Move X Y g :=
  ⟨a, ha, e, ht, fun Q Q' _ _ h => conj _ Q _ Q' a.transports_pullback h⟩

def weyl (c : ℂ) : WeylValue A B :=
  value X.coordinates Y.coordinates u.a u.act X.R c

theorem comp (v : Move Y Z h) (t : Move X Z (h * g)) (c d : ℂ) :
    WeylValue.ProductOn (u.weyl c) (v.weyl d) (t.weyl (d * c)) := by
  have hr : t.a.rep = v.a.rep * u.a.rep := by rw [t.rep, v.rep, u.rep]
  exact product X.coordinates Y.coordinates Z.coordinates hr u.act v.act t.act X.R Y.R
    (X.mul _ X.source _ u.target _ t.target)
    (u.conjugates _ _ t.target v.target (literal hr).transports_pullback) c d

end Move

/-- A set of inducing models closed under a prescribed collection of
literal lift products. The scalar of a left translation can be recorded
independently of its representative. -/
structure System (G : Type g) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (V : Type r) [AddCommGroup V] [Module ℂ V] where
  objects : Set (Inducing.{g,r} G)
  model : ∀ A ∈ objects, Model V A
  allowed : Inducing.{g,r} G → Inducing.{g,r} G → G → Prop
  ends : ∀ {A B g}, allowed A B g → A ∈ objects ∧ B ∈ objects
  closed : ∀ {A B C g h}, allowed A B g → allowed B C h → allowed A C (h * g)
  move : ∀ {A B g} (h : allowed A B g),
    Move (model A (ends h).1) (model B (ends h).2) g

namespace System
variable (S : System G V)

/-- The label records the element of the group and the nonzero left
scalar. The choice of a normalized family at a vertex is fixed. -/
def weylSystem : WeylSystemOn.{g,r,g} G (G × ℂˣ) where
  available A B w := S.allowed A B w.1
  value {_ _ w} h := (S.move h).weyl w.2
  product {_ _ _ u v} x y :=
    ⟨S.closed x y, ((S.move x).comp (S.move y) (S.move (S.closed x y)) u.2 v.2).compatible⟩

theorem represents {g : G} (h : S.allowed A B g) (c : ℂˣ) :
    S.weylSystem.Represents (g,c) ((S.move h).weyl c).op := ⟨h, rfl⟩

/-- In common-Levi coordinates the two vertical moves have identity
representatives and the two reflections have the same representative.
The scalar condition on the reflections is explicit. -/
theorem four (X : Rectangle.{g,r} G) (g : G) (c : ℂˣ)
    (a : S.allowed X.P₂ X.P₁ 1) (b : S.allowed X.P₁ X.P₀ 1)
    (u : S.allowed X.P₀ X.wP₀ g) (v : S.allowed X.P₂ X.wP₂ g)
    (a' : S.allowed X.wP₂ X.wP₁ 1) (b' : S.allowed X.wP₁ X.wP₀ 1)
    (ha : X.reorder = ((S.move a).weyl 1).op)
    (hb : X.long = ((S.move b).weyl 1).op)
    (hu : X.bottom = ((S.move u).weyl c).op)
    (hv : X.sorted = ((S.move v).weyl c).op)
    (ha' : X.reorder' = ((S.move a').weyl 1).op)
    (hb' : X.long' = ((S.move b').weyl 1).op) :
    Nonempty X.FourProducts := by
  apply S.weylSystem.four X 1 1 (g,c) (Commute.one_right _)
  · exact ⟨a, ha⟩
  · exact ⟨b, hb⟩
  · exact ⟨u, hu⟩
  · rw [inv_one, one_mul, mul_one]
    exact ⟨v, hv⟩
  · exact ⟨a', ha'⟩
  · exact ⟨b', hb'⟩

end System

end FlagLiftProducts
end Langlands.Endoscopy.CoTempered.MainDiagram
