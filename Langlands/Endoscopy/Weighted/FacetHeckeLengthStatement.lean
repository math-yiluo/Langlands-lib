import Langlands.Endoscopy.Weighted.FacetIwahoriHecke

/-! # Length and parameter rules for products of motions -/

namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard

universe i x y r

/-- Walls separating two points, with both endpoints excluded. -/
def crossingWalls {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    (t : Transport R k) (p q : ToralPoint D ℚ) : Set (Set (ToralPoint D ℚ)) :=
  {H | t.IsWall H ∧ Separates H p q}

/-- Length and parameter rules deduced from finite separation and the action on
walls. Only the parameter rule needs invariance of individual wall parameters. -/
def LengthRulesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] {t : Transport R k}
    {v₀ c₀ : ToralPoint D ℚ},
    (∀ x y, t.Position x → t.Position y → (t.crossingWalls x y).Finite) →
    (∀ (n : t.iwahoriWeyl v₀) H, t.IsWall H → t.IsWall (n.val '' H)) →
    t.Regular c₀ →
    (∀ m n : t.iwahoriWeyl v₀,
      Disjoint (t.crossingWalls ((m⁻¹).val c₀) c₀) (t.crossingWalls c₀ (n.val c₀)) →
      t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n) ∧
    (∀ m n : t.iwahoriWeyl v₀, t.length c₀ n = 0 →
      t.length c₀ ↑(m * n) = t.length c₀ m) ∧
    (∀ m s : t.iwahoriWeyl v₀, t.IsReflection c₀ s →
      t.length c₀ ↑(m * s) = t.length c₀ m + 1 ∨ t.length c₀ m = t.length c₀ ↑(m * s) + 1) ∧
    ((∀ (n : t.iwahoriWeyl v₀) H, t.IsWall H → t.wallParam (n.val '' H) = t.wallParam H) →
      ∀ m n : t.iwahoriWeyl v₀, t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n →
        t.param c₀ ↑(m * n) = t.param c₀ m * t.param c₀ n)

end Langlands.Endoscopy.Weighted.Facet.Transport
