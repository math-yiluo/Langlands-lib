import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Stable conjugacy preserves regular ellipticity -/

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary

/-- Geometrically conjugate points have the same regularity and ellipticity
relative to a fixed central scalar torus. -/
def SimilitudeStableRegularity : Prop :=
  ∀ (F : Type) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsSeparated G.X.hom]
    (i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (elliptic : Bool)
    (x y : G.affinePoints (CommAlgCat.of F F)),
    IsCentral i → IsSimilitudeRegular i elliptic x → SimilitudeStablyConjugate x y →
      IsSimilitudeRegular i elliptic y

end Langlands.BaseChange.Unitary
