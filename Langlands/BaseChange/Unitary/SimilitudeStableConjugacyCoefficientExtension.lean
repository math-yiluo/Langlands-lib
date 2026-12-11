import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Invariance of geometric conjugacy under coefficient extension -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- Two rational points of an affine group of finite type are geometrically
conjugate exactly when their images over an extension field are geometrically
conjugate. -/
def SimilitudeStableConjugacyCoefficientExtension : Prop :=
  ∀ {k E : Type} [Field k] [Field E] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x y : G.affinePoints (CommAlgCat.of k k)),
    SimilitudeStablyConjugate (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) x)
        (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) y) ↔
      SimilitudeStablyConjugate x y

end Langlands.BaseChange.Unitary
