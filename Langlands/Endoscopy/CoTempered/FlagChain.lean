import Langlands.Endoscopy.CoTempered.FlagTransport

/-! # Same-Levi tests at the flags traversed by a path -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
open GenericIntertwining

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B C : Inducing.{g,r} G}
  {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- A section model with no choice of a family of same-Levi operators. -/
structure Vertex (V : Type r) [AddCommGroup V] [Module ℂ V] (A : Inducing.{g,r} G) where
  D : Parabolic G
  π : Representation ℂ D.M V
  coordinates : A.act.Equiv (D.ind π)

structure Arrow (X : Vertex V A) (Y : Vertex V B) where
  a : Lift X.D Y.D
  act : Y.π = a.act X.π
  R : SameLeviFamily X.D.M X.π
  c : ℂ

namespace Arrow
variable {X : Vertex V A} {Y : Vertex V B} {Z : Vertex V C}

/-- The concrete identification acts by the identity on the fixed
inducing vector space. This determines the transported representation. -/
def ofIdentity (a : Lift X.D Y.D) (i : (a.act X.π).Equiv Y.π) (hi : ∀ v, i v = v)
    (R : SameLeviFamily X.D.M X.π) (c : ℂ) : Arrow X Y where
  a := a
  act := by
    ext m v
    have h : i (a.act X.π m v) = Y.π m (i v) := LinearMap.congr_fun (i.isIntertwining' m) v
    rw [hi, hi] at h
    exact h.symm
  R := R
  c := c

variable (u : Arrow X Y) (v : Arrow Y Z)

def weyl : WeylValue A B := value X.coordinates Y.coordinates u.a u.act u.R u.c

/-- Recover the exact Weyl presentation, including the target identification,
from the action of that identification on section values. -/
theorem weyl_eq (t : (Y.D.ind (u.a.act X.π)).Equiv B.act)
    (ht : ∀ f x, Y.D.eval Y.π (Y.coordinates (t f)) x = Y.D.eval (u.a.act X.π) f x) :
    (⟨X.D,Y.D,u.a,V,X.π,u.R,u.c,X.coordinates,t⟩ : WeylValue A B) = u.weyl := by
  have eq : t = output Y.coordinates u.act := by
    ext f : 2
    apply Y.coordinates.toLinearEquiv.injective
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact (ht f g).trans (output_eval Y.coordinates u.act f g).symm
  rw [eq]
  rfl

/-- Literal multiplication of lifts, with no change to the family at the
initial vertex. This construction uses no operator product formula. -/
def through : Arrow X Z := by
  let w : Lift X.D Z.D := ⟨v.a.rep * u.a.rep, fun x => by
    rw [u.a.carries, v.a.carries, mul_inv_rev]; simp only [mul_assoc]⟩
  refine ⟨w, ?_, u.R, v.c * u.c⟩
  rw [v.act, u.act]
  exact ((literal (a := u.a) (b := v.a) (w := w) rfl).act X.π).symm

/-- A single triple for the same-Levi product and a single pair for
conjugation by the first lift. -/
def Tests : Prop :=
  (u.R u.a.pullback (u.through v).a.pullback).comp (u.R X.D.toLevi u.a.pullback) =
    u.R X.D.toLevi (u.through v).a.pullback ∧
  NaturalAt (D := X.D) (E := Y.D) u.a.rep u.R v.R u.a.pullback (u.through v).a.pullback
    Y.D.toLevi v.a.pullback

theorem tests_of_flags {S : Set (LeviParabolic X.D.M)}
    (h : u.R.MultiplicativeOn S) (h₀ : X.D.toLevi ∈ S) (h₁ : u.a.pullback ∈ S)
    (h₂ : (u.through v).a.pullback ∈ S)
    (hc : SameLeviFamily.Conjugates u.a u.R (transported u.act v.R)) : u.Tests v := by
  let w := literal (a := u.a) (b := v.a) (w := (u.through v).a) rfl
  exact ⟨h _ h₀ _ h₁ _ h₂, (naturalAt_iff u.act u.a.transports_pullback
    w.transports_pullback u.R v.R).mpr (hc _ _ _ _ _ _)⟩

theorem compatible (h : u.Tests v) : u.weyl.Compatible v.weyl (u.through v).weyl := by
  let w := literal (a := u.a) (b := v.a) (w := (u.through v).a) rfl
  exact (product X.coordinates Y.coordinates Z.coordinates (a := u.a) (b := v.a)
    (w := (u.through v).a) rfl u.act v.act (u.through v).act u.R v.R h.1
    ((naturalAt_iff u.act u.a.transports_pullback w.transports_pullback u.R v.R).mp h.2)
    u.c v.c).compatible

/-- Only the entry of the family used by the direct operator matters. -/
theorem direct {u' : Arrow X Y} (ha : u.a.rep = u'.a.rep) (hc : u.c = u'.c)
    (hR : u.R X.D.toLevi u.a.pullback = u'.R X.D.toLevi u.a.pullback) :
    u.weyl.op = u'.weyl.op := by
  obtain ⟨⟨g, _⟩, _, R, c⟩ := u
  obtain ⟨⟨g', _⟩, _, S, d⟩ := u'
  change g = g' at ha
  change c = d at hc
  subst g' d
  unfold weyl value WeylValue.op Lift.normalizedOperator
  dsimp only at hR ⊢
  rw [hR]

end Arrow

/-- The four products with their own direct values. To identify the
two direct operators one needs agreement of one same-Levi entry. -/
structure Chains (V : Type r) [AddCommGroup V] [Module ℂ V] (T : Rectangle.{g,r} G) where
  X₂ : Vertex V T.P₂
  X₁ : Vertex V T.P₁
  X₀ : Vertex V T.P₀
  Y₂ : Vertex V T.wP₂
  Y₁ : Vertex V T.wP₁
  Y₀ : Vertex V T.wP₀
  a : Arrow X₂ X₁
  b : Arrow X₁ X₀
  c : Arrow X₀ Y₀
  s : Arrow X₂ Y₂
  a' : Arrow Y₂ Y₁
  b' : Arrow Y₁ Y₀
  rep : c.a.rep * (b.a.rep * a.a.rep) = b'.a.rep * (a'.a.rep * s.a.rep)

namespace Chains
variable {T : Rectangle.{g,r} G} (P : Chains V T)

abbrev left := (P.a.through P.b).through P.c
abbrev right := (P.s.through P.a').through P.b'

def Tests : Prop :=
  P.a.Tests P.b ∧ (P.a.through P.b).Tests P.c ∧ P.s.Tests P.a' ∧ (P.s.through P.a').Tests P.b' ∧
  P.c.c * (P.b.c * P.a.c) = P.b'.c * (P.a'.c * P.s.c) ∧
  P.a.R P.X₂.D.toLevi P.left.a.pullback = P.s.R P.X₂.D.toLevi P.left.a.pullback

theorem paths (law : NormalizedProductOnStatement.{g,r}) (h : P.Tests)
    (ha : T.reorder = P.a.weyl.op) (hb : T.long = P.b.weyl.op)
    (hc : T.bottom = P.c.weyl.op) (hs : T.sorted = P.s.weyl.op)
    (ha' : T.reorder' = P.a'.weyl.op) (hb' : T.long' = P.b'.weyl.op) :
    T.leftPath = T.rightPath := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Rectangle.leftPath Rectangle.rightPath
  rw [ha,hb,hc,hs,ha',hb',(P.a.compatible P.b h₁).comp law,
    ((P.a.through P.b).compatible P.c h₂).comp law, (P.s.compatible P.a' h₃).comp law,
    ((P.s.through P.a').compatible P.b' h₄).comp law]
  exact P.left.direct (u' := P.right) P.rep h₅ h₆

end Chains
end Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
