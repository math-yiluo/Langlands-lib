import Langlands.Ngo.Hitchin.PicardModelComponents
import Langlands.Ngo.Hitchin.PicardModel.FrameLifts

/-! # Picard components of two generically isomorphic models on a curve -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Picard components of two generically isomorphic smooth affine connected
commutative group schemes on a smooth proper connected curve correspond. -/
theorem picardModelComponents : PicardModelComponentsStatement.{u} := by
  intro k _ _ X _ _ _ J K _ _ _ _ _ _ i V hn hi
  obtain ⟨Z, z, _, _, _, _, hl⟩ := CongruenceLift.curve_mark X i hn hi
  exact MarkedReduction.bijective_of_covers z i (CongruenceLift.coverLifts z i hl)
    (CongruenceLift.adaptedDetermines z i hl)

end Langlands.Ngo.Hitchin
