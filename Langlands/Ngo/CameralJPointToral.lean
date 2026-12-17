import Langlands.Ngo.CameralComparison
import Langlands.Ngo.CameralSectionPoints

/-! # The stabilizer points of a Kostant section over the toral base

The base `toralBase k P` of the Kostant section is definitionally the scheme `Spec R` of the
invariant ring `R` over `Spec k`. This module records, for the stabilizer `J` of a section over
`toralBase k P`, the formula for the underlying scheme map of the image of a point of `J` in `G`,
written with the structure map of `toralBase k P` (the form used by `Cameral.IsComparison`). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo.CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum

set_option maxHeartbeats 4000000 in
/-- The underlying scheme map of `Cameral.jPoint b ε A a'` is the composite of the inclusion of
`J` into the base change of `G` with the first projection of the pullback along the structure
map of `toralBase k P`. -/
theorem jPoint_left_toralBase (b : SchemeAction G (Lie.vectorScheme G))
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra ℜ A] [IsScalarTower k ℜ A]
    (a' : affinePoints (regularCentralizer b ε) (CommAlgCat.of (CommRingCat.of ℜ) A)) :
    (a' ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
      (Cameral.jPoint b ε A a').left :=
  (Cameral.jPoint_left b ε A a').symm

end Langlands.Ngo.CameralValues
