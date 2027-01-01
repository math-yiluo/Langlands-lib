import Langlands.Representation.CuspidalInduction.LocalCenter.Selection
import Langlands.Representation.CuspidalInduction.Geometry

noncomputable section
namespace CuspidalInduction.LocalCenter
open scoped NNReal
universe uk u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]

structure System (D : Geometry G T) (κ : Type uk) [Field κ] (b : ℝ≥0) (l : List ℝ≥0) where
  atPoint : ∀ x, Sel κ (D.K x b)
  equiv : ∀ g x, Sel.Moves (D.conj g x b) (atPoint x) (atPoint (g • x))
  face : ∀ {x y}, (h : (D.grid b l).A.face x y) → atPoint y ≤ (atPoint x).up (D.nested b l h)
  finite : ∀ x, (atPoint x).Finite

variable {D : Geometry G T} {κ : Type uk} [Field κ] {b : ℝ≥0} {l : List ℝ≥0}

def System.support (E : System D κ b l) : Set T := {x | ∃ N, (E.atPoint x).keep N}

end CuspidalInduction.LocalCenter
