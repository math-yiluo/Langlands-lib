import Langlands.Stabilization.Descent.PGL2Involution
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.GeneralLinear
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Field coordinates of the split adjoint quotient in the involution example -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Matrix

namespace PGL2Involution

abbrev OverQ := GroupScheme (Spec (CommRingCat.of ℚ))
abbrev GLscheme := GeneralLinear.groupScheme (Fin 2) (CommRingCat.of ℚ)

variable {G : OverQ} (q : GLscheme ⟶ G)

/-- The maps to projective field coordinates are determined by their pullbacks. -/
def Coordinates (k : Type) [Field k] [Algebra ℚ k] : Prop :=
  let R := CommAlgCat.of ℚ k
  ∃ e : G.affinePoints R ≃* PGL2 k,
    ∀ x : GLscheme.affinePoints R, e (GLscheme.affinePointsTarget q R x) =
      ProjGenLinGroup.mk (GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of ℚ) R x)

/-- The rational point used in the full scheme centralizer. -/
def point : rationalPoints G :=
  let R := CommAlgCat.of ℚ ℚ
  rationalPoints.map q ((GaloisPointComparison.rationalCoeffEquiv ℚ GLscheme).symm
    ((GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of ℚ) R).symm (M ℚ)))

end PGL2Involution

open PGL2Involution

/-- The scheme quotient exists, is split, and has the specified projective coordinates
on every field over the ground field, including the completions. -/
def PGL2QuotientStatement : Prop :=
  (∃ (G : OverQ) (q : GLscheme ⟶ G), IsAdjointQuotient q) ∧
  ∀ (G : OverQ) (q : GLscheme ⟶ G), IsAdjointQuotient q →
    HasSplitMaximalTorus G ∧ IsQuasiSplit G ∧
    ∀ (k : Type) [Field k] [Algebra ℚ k], PGL2Involution.Coordinates q k

end Langlands.Stabilization.Descent
