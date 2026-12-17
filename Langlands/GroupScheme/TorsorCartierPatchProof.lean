import Langlands.GroupScheme.TorsorCartier.AffinePatching
import Langlands.GroupScheme.TorsorCartier.Equivalence

/-! # Beauville–Laszlo patching for fppf torsors -/

universe u

namespace Langlands.GroupScheme.FppfTorsor

/-- Restriction to a Cartier patch is an equivalence for fppf torsors under
an affine flat group scheme locally of finite presentation. -/
theorem cartierPatchingStatement : CartierPatchingStatement.{u} := by
  intro S G _ _ _ I U D K i j c
  exact Cartier.equivalence G c (Cartier.affineObjects c) (Cartier.affineArrows c)

end Langlands.GroupScheme.FppfTorsor
