import Langlands.Endoscopy.Weighted.FacetIwahoriHecke

/-! # Universal property and spanning for the common Iwahori–Hecke algebra -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r w u

/-- The defining relations give the universal property and, with the length
rules for the extended group, imply spanning by the standard elements. -/
def HeckePresentationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    (t : Transport R k) (v₀ c₀ : ToralPoint D ℚ) (A : Type w) [CommRing A] [Algebra ℝ A],
    (∀ {B : Type u} [Semiring B] [Algebra A B] (T : t.iwahoriWeyl v₀ → B),
      T 1 = 1 →
      (∀ m n : t.iwahoriWeyl v₀, t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n →
        T m * T n = T (m * n)) →
      (∀ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s → T s * T s =
        algebraMap ℝ A (t.param c₀ s - 1) • T s + algebraMap ℝ A (t.param c₀ s) • (1 : B)) →
      ∃! φ : t.Hecke v₀ c₀ A →ₐ[A] B, ∀ n, φ (t.heckeBasis v₀ c₀ A n) = T n) ∧
    ((∀ n z : t.iwahoriWeyl v₀, t.length c₀ z = 0 → t.length c₀ ↑(n * z) = t.length c₀ n) →
     (∀ n s : t.iwahoriWeyl v₀, t.IsReflection c₀ s →
       t.length c₀ ↑(n * s) = t.length c₀ n + 1 ∨ t.length c₀ n = t.length c₀ ↑(n * s) + 1) →
     (∀ n : t.iwahoriWeyl v₀, 0 < t.length c₀ n →
       ∃ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s ∧ t.length c₀ n = t.length c₀ ↑(n * s) + 1) →
     Submodule.span A (Set.range (t.heckeBasis v₀ c₀ A)) = ⊤)

end Langlands.Endoscopy.Weighted.Facet
