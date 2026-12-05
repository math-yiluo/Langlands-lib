import Langlands.Correspondence.Laumon.AdicEulerPoincareProof
import Langlands.Correspondence.Laumon.AffineLineEulerPoincareReduction
import Langlands.Correspondence.Laumon.InfinitySheafSwanProof
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.OpenImmersionSheafSwan

/-!
# The Grothendieck–Ogg–Shafarevich formula on the affine line

The proper-curve formula applied to the extension by zero to the projective line yields
`AffineLineEulerPoincareStatement` via `affineLineEulerPoincareReduction`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The affine-line Grothendieck–Ogg–Shafarevich formula with the Swan term at infinity. -/
theorem affineLineEulerPoincare : AffineLineEulerPoincareStatement.{u} :=
  affineLineEulerPoincareReduction adicEulerPoincare localTermsStatement openImmersionSheafSwan
    infinitySheafSwan

end Langlands.Henniart.Laumon
