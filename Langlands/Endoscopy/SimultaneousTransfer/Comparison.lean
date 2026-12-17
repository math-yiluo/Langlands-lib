import Langlands.Endoscopy.SimultaneousTransfer.Filtration
import Langlands.Endoscopy.SimultaneousTransfer.RowRestriction

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

namespace Layers

variable {D : Diagram.{u,v,w}} (L : Layers D)

/-- Geometric comparison of regular orbital rows. For a relevant occurrence
use the same Levi transfer after every allowed change of identification. -/
structure RowComparison (m : D.Rows) : Prop where
  top : ∀ e, ∀ a ∈ D.aut (D.top e),
    (m e).Restricts (m e) LinearMap.id a.toLinearMap
  relevant : ∀ p i (h : L.label i = some p), ∃ n : Matching (D.levi p) (D.stable i),
    n.IsTransfer (L.transfer p i h) ∧
    ∀ e r (eq : D.pair e r = i), ∀ a ∈ D.aut i,
      (m e).Restricts n (D.constant p)
        (a.toLinearMap.comp (eq ▸ D.restrict e r))
  irrelevant : ∀ e r, (m e).EmptyRestriction (D.auxRestrict e r)

end Layers

/-- The same extended coordinate accounts for every restriction to a given
pair, including changes of identification by pair automorphisms. -/
def ComparisonFromRowsStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (L : Layers D) (m : D.Rows),
    D.Covered → L.RowComparison m → ∀ T, D.Transfers m T →
    ∃ U, L.Comparison T U ∧
      ∀ i e r (eq : D.pair e r = i), ∀ a ∈ D.aut i, ∀ x,
        a ((eq ▸ D.restrict e r : (D.stable (D.top e)).Q →ₗ[ℂ] (D.stable i).Q) (T x e)) = U x i

end Langlands.Endoscopy.SimultaneousTransfer
