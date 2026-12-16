import Langlands.Ngo.Hitchin.Base
import Langlands.GroupScheme.FppfTorsor
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # The groupoid of bundles on a curve family, Ngô §4.2.2 -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) (G : GroupScheme X.left) (S : Over B)

/-- The group scheme pulled back from the curve to the family. -/
abbrev familyGroup : GroupScheme (family X S).left :=
  (GroupScheme.baseChange (family X S).hom).obj G

/-- The fibre of the groupoid of bundles over a test scheme. -/
abbrev Bun := FppfTorsor (familyGroup X G S)

/-- The total space of a bundle is affine over the curve family for affine `G`. -/
theorem Bun.affine [IsAffineHom G.X.hom] (P : Bun X G S) : IsAffineHom P.X.hom := by
  have : IsAffineHom (familyGroup X G S).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (family X S).hom)
    exact isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (family X S).hom) ‹IsAffineHom G.X.hom›
  exact FppfTorsor.affine P

end Langlands.Ngo.Hitchin
