import Langlands.Ngo.Hitchin.Cameral
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Reducedness of the cameral curve

The geometric reducedness argument of Ngô, Lemma 4.5.1, p. 61, applied to an
integral locally noetherian curve after extension of the ground field.
-/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

universe u

/-- If the toral map is finite flat and étale over the regular semisimple
open, a parameter in the heart on an integral locally noetherian curve
gives a cover étale over a dense open and reduced everywhere. -/
def CameralReducedStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) [Smooth X.hom] {S : Over B}
    [IsIntegral (family X S).left] [IsLocallyNoetherian (family X S).left]
    {T C : Over X.left} (π : T ⟶ C) [IsFinite π.left] [Flat π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C S)
    (s : S.left), s ∈ genericallyRegular X rs a →
      Dense (regularOpen X rs a : Set (family X S).left) ∧
      Etale ((cameralCover X π a).hom ∣_ regularOpen X rs a) ∧
      IsReduced (cameralCover X π a).left

end Langlands.Ngo.Hitchin
