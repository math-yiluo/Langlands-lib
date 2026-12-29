import Langlands.Endoscopy.Weighted.FacetHeckeFormula

/-! # Apartment action and grade filtrations of a common motion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u

/-- In a realized chart a common motion splits into translation and spherical
factors. When it has a lift, its action on the positions transports the grade
filtrations and preserves the walls and the alcove relation. -/
def HeckeMotionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
    {t : Transport R k} {v₀ : ToralPoint D ℚ},
    C.Realizes t → t.Position v₀ → ∀ n : t.iwahoriWeyl v₀,
      (∃ a p : t.iwahoriWeyl v₀, t.IsTranslation a.val (n.val v₀ - v₀) ∧
        n = a * p ∧ p.val v₀ = v₀) ∧
      ∀ (_f : C.Coordinates) (g : rationalPoints C.G), C.Lifts t n g →
        (∀ v, t.Position v → ∃ τ : ∀ d, t.grade v d ≃+ t.grade (n.val v) d,
          t.Sends n (fun d z => τ d z)) ∧
        (∀ H, t.IsWall H → t.IsWall (n.val '' H)) ∧
        (∀ v, t.Position v → (t.Regular (n.val v) ↔ t.Regular v)) ∧
        ∀ v w, t.Position v → t.Position w →
          (t.SameAlcove (n.val v) (n.val w) ↔ t.SameAlcove v w)

end Langlands.Endoscopy.Weighted.Facet
