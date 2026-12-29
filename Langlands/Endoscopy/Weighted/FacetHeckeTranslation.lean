import Langlands.Endoscopy.Weighted.FacetHeckeFormula

/-! # Translation of parabolic heights by apartment translations -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w

/-- If a rational point lifts a translation on every position, left
multiplication shifts the Iwasawa height by the projection of its
displacement onto the flat of the Levi. -/
def HeckeTranslationHeightStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q)
    {n : t.iwahoriWeyl v₀} {d : rationalPoints Y.C.G} {l : ToralPoint D ℚ},
    t.Invariant e → t.Position v₀ → Y.C.Lifts t n d → t.IsTranslation n l →
    ∀ x : rationalPoints Y.C.G,
      J.heightVector (d * x) = t.flatHeight e T l + J.heightVector x

end Langlands.Endoscopy.Weighted.Facet
