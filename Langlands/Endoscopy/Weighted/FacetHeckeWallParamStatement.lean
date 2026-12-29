import Langlands.Endoscopy.Weighted.FacetIwahoriHecke

/-! # Invariance of wall parameters under grade transport -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r

/-- The wall parameter is intrinsic to the filtration data of a wall inside the
apartment when the minimal roots are constant on positions. -/
def WallParamTransportStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {v : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}
    {n : Equiv.Perm (ToralPoint D ℚ)},
    (∀ a : R, a.val ∈ t.minimalRoots → ∀ u w, t.Position u → t.Position w →
      u (D.datum.root a) = w (D.datum.root a)) →
    t.IsWall H → t.IsWall (n '' H) → v ∈ H →
    ∀ σ : ∀ d, t.grade v d ≃+ t.grade (n v) d, t.Sends n (fun d z => σ d z) →
      t.wallParam (n '' H) = t.wallParam H

end Langlands.Endoscopy.Weighted.Facet
