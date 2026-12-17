import Langlands.CategoryTheory.GroupoidCardinality
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.SingleObj
import WeilConjectures.Mathlib.CategoryTheory.Endofunctor.Algebra

/-! # Fixed objects and multiplicative weights around one cycle -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe u v w

namespace Cycle

variable {d : ℕ} {C : Fin (d + 1) → Type u} [∀ i, Category.{v} (C i)]
  (F : ∀ i : Fin d, C i.castSucc ⥤ C i.succ) (T : C (Fin.last d) ⥤ C 0)

/-- Move each coordinate forward by one edge, including the final edge back to zero. -/
def shift : (∀ i, C i) ⥤ (∀ i, C i) :=
  Functor.pi' (Fin.cases (CategoryTheory.Pi.eval C (Fin.last d) ⋙ T)
    (fun i => CategoryTheory.Pi.eval C i.castSucc ⋙ F i))

/-- Travel from zero to `i` without going around the final edge. -/
def path : ∀ i, C 0 ⥤ C i :=
  Fin.induction (𝟭 _) (fun i a => a ⋙ F i)

/-- One full turn starting at zero. -/
def loop : C 0 ⥤ C 0 := path F (Fin.last d) ⋙ T

/-- Compose structure arrows along the path ending at `i`. -/
def partialArrow (x : IsoAlgebra (shift F T)) :
    ∀ i, (path F i).obj (x.carrier 0) ⟶ x.carrier i :=
  Fin.induction (𝟙 _) (fun i f => (F i).map f ≫ x.obj.str i.succ)

/-- Full structure arrow at zero. -/
def round (x : IsoAlgebra (shift F T)) : (loop F T).obj (x.carrier 0) ⟶ x.carrier 0 :=
  T.map (partialArrow F T x (Fin.last d)) ≫ x.obj.str 0

end Cycle

open Langlands.GroupoidCardinality.Cycle

/-- Descent for one cycle, with the product of compatible multiplicative arrow weights. -/
def CycleStatement : Prop :=
  ∀ (d : ℕ) (C : Fin (d + 1) → Type u) [∀ i, Category.{v} (C i)] [∀ i, IsGroupoid (C i)]
    (F : ∀ i : Fin d, C i.castSucc ⥤ C i.succ) (T : C (Fin.last d) ⥤ C 0),
    ∃ E : IsoAlgebra (shift F T) ≌ IsoAlgebra (loop F T),
    ∃ e : E.functor ⋙ IsoAlgebra.forget (loop F T) ≅
      IsoAlgebra.forget (shift F T) ⋙ CategoryTheory.Pi.eval C 0,
    (∀ x, (E.functor.obj x).obj.str ≫ e.hom.app x =
      (loop F T).map (e.hom.app x) ≫ round F T x) ∧
    ∀ (K : Type w) [Field K] [CharZero K] (w : ∀ i, C i ⥤ SingleObj Kˣ),
      (∀ (i : Fin d) {a b : C i.castSucc} (f : a ⟶ b),
        (w i.succ).map ((F i).map f) = (w i.castSucc).map f) →
      (∀ {a b : C (Fin.last d)} (f : a ⟶ b), (w 0).map (T.map f) = (w (Fin.last d)).map f) →
      ∃ a : Weight (IsoAlgebra (loop F T)) K,
        (∀ y, a.val y = ((w 0).map y.obj.str : Kˣ).val) ∧
        (∀ x, a.val (E.functor.obj x) = ∏ i, ((w i).map (x.obj.str i) : Kˣ).val) ∧
        ∀ h : IsFinite (IsoAlgebra (loop F T)), ∃ H : IsFinite (IsoAlgebra (shift F T)),
          weightedCard H (a.pullback E.functor) = weightedCard h a

end Langlands.GroupoidCardinality
