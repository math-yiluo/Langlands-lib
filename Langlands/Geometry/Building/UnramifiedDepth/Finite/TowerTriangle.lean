import Mathlib.Logic.Function.Basic

/-! # Compatibility of the maps in a translated tower -/

namespace Langlands.Geometry.Building.MoyPrasadHom

universe u v w z

/-- In the translated coordinates over the intermediate field, the two
extensions followed by the upper comparison agree with direct extension. -/
def TowerTriangle {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (t : B → B) (g : B → C) (h : C → D) (a : A → D) : Prop :=
  ∀ x, h (g (t (f x))) = a x

end Langlands.Geometry.Building.MoyPrasadHom
