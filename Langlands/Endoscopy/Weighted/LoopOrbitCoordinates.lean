import Langlands.Endoscopy.Weighted.CoarseFixedMass
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-! # From a diagonal loop presentation to principal orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory
universe u v w s t r d a b
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Local factors `X`, global torsors `B`, and loop labels `Z`. The change of
global factor is measured in the opposite direction to the local action. -/
structure LoopPresentation (T : Type u) [Category.{v} T] (X : Type w) (B : Type s) (Z : Type t) where
  pair : X → B → T
  cover : ∀ q : T, ∃ x b, Nonempty (q ≅ pair x b)
  move : Z → X → X
  Change : Z → B → B → Type r
  arrows : ∀ x y c d, (Σ z : {z // move z x = y}, Change z.val c d) ≃ (pair x c ⟶ pair y d)

namespace LoopPresentation
variable {T : Type u} [Category.{v} T] {X : Type w} {B : Type s} {Z : Type t}
  (L : LoopPresentation.{u,v,w,s,t,r} T X B Z) (cut : ObjectProperty T)
  (P : Type d) [Group P] (M : Type a) [MulAction P M] (A : Type b)

/-- `M` consists of retained points with marked and away coordinates. `P` acts by
principal changes. The fibre over a local loop and an away translation is the space
of global torsor comparisons for that loop. -/
structure Coordinates where
  marks : M → X
  away : M → A
  separate : ∀ m n, marks m = marks n → away m = away n → m = n
  torsor : A → B
  retained : ∀ x a, cut (L.pair x (torsor a)) ↔ ∃ m, marks m = x ∧ away m = a
  generate : ∀ c, ∃ z a, Nonempty (L.Change z c (torsor a))
  label : P → Z
  shift : P → A → A
  marks_smul : ∀ p m, marks (p • m) = L.move (label p) (marks m)
  away_smul : ∀ p m, away (p • m) = shift p (away m)
  principal : ∀ z a b, {p // label p = z ∧ shift p a = b} ≃ L.Change z (torsor a) (torsor b)

namespace Coordinates
variable {L cut P M A} (D : L.Coordinates cut P M A)

/-- A retained point determines a pair in the truncated fibre. -/
def object (m : M) : cut.FullSubcategory :=
  ⟨L.pair (D.marks m) (D.torsor (D.away m)), (D.retained _ _).mpr ⟨m, rfl, rfl⟩⟩

private def labels (m n : M) : {p : P // p • m = n} ≃
    Σ z : {z // L.move z (D.marks m) = D.marks n},
      {p // D.label p = z.val ∧ D.shift p (D.away m) = D.away n} where
  toFun p := ⟨⟨D.label p.val, (D.marks_smul _ _).symm.trans (congrArg D.marks p.property)⟩,
    ⟨p.val, rfl, (D.away_smul _ _).symm.trans (congrArg D.away p.property)⟩⟩
  invFun z := ⟨z.2.val, D.separate _ _
    (by rw [D.marks_smul, z.2.property.1, z.1.property])
    ((D.away_smul _ _).trans z.2.property.2)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨z, hz⟩, p, hp, ha⟩
    dsimp at hp
    subst z
    rfl

private def principalArrows (m n : ActionCategory P M) : (m ⟶ n) ≃ {p : P // p • m.back = n.back} where
  toFun f := ⟨f.hom, f.map_val⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bijection on individual Hom sets, without requiring compatibility of chosen
loop identifications with composition. -/
def homEquiv (m n : ActionCategory P M) : (m ⟶ n) ≃ (D.object m.back ⟶ D.object n.back) :=
  (principalArrows m n).trans <| (D.labels m.back n.back).trans <|
    (Equiv.sigmaCongrRight fun z : {z // L.move z (D.marks m.back) = D.marks n.back} =>
      D.principal z.val (D.away m.back) (D.away n.back)).trans <|
      (L.arrows _ _ _ _).trans
        (cut.fullyFaithfulι.homEquiv (X := D.object m.back) (Y := D.object n.back)).symm

variable [IsGroupoid T]

theorem covers [cut.IsClosedUnderIsomorphisms] (q : cut.FullSubcategory) :
    ∃ m, Nonempty (q ≅ D.object m) := by
  obtain ⟨x, c, ⟨e⟩⟩ := L.cover q.obj
  obtain ⟨z, a, ⟨h⟩⟩ := D.generate c
  let f := e ≪≫ asIso (L.arrows x (L.move z x) c (D.torsor a) ⟨⟨z, rfl⟩, h⟩)
  obtain ⟨m, hm, ha⟩ := (D.retained _ _).mp (cut.prop_of_iso f q.property)
  refine ⟨m, ⟨cut.isoMk ?_⟩⟩
  change q.obj ≅ L.pair (D.marks m) (D.torsor (D.away m))
  rw [hm, ha]
  exact f

/-- Coarse points and finite automorphisms on the truncated fibre give the same
data on the principal action groupoid. -/
def coarse [cut.IsClosedUnderIsomorphisms] {U : Type*} (π : CoarseClasses cut.FullSubcategory U) :
    CoarseClasses (ActionCategory P M) U where
  point m := π.point (D.object m.back)
  onto u := by
    obtain ⟨q, rfl⟩ := π.onto u
    obtain ⟨m, ⟨e⟩⟩ := D.covers q
    exact ⟨ActionCategory.objEquiv P M m, (π.same _ _).mpr ⟨e.symm⟩⟩
  same m n := by
    rw [π.same]
    constructor
    · rintro ⟨e⟩
      exact ⟨asIso ((D.homEquiv m n).symm e.hom)⟩
    · rintro ⟨e⟩
      let f := D.homEquiv m n e.hom
      exact ⟨cut.isoMk (asIso f.hom)⟩
  finite m := by
    let := π.finite (D.object m.back)
    exact Finite.of_equiv _ (D.homEquiv m m).symm

end Coordinates
end LoopPresentation
end Langlands.Endoscopy.Weighted
